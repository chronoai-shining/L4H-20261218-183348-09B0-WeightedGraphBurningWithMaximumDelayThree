from functools import cache
from itertools import combinations, combinations_with_replacement
from pair_attachments import fit, remaining_intervals

def adjacencies(attachment):
    edges = [(i, i + 1) for i in range(33)]
    for j, position in enumerate(attachment):
        root = 34 + 2 * j
        edges.extend([(root, root + 1), (position, root)])
    return edges

def solve(attachment):
    neighborhoods = [1 << i for i in range(40)]
    for i, j in adjacencies(attachment):
        neighborhoods[i] |= 1 << j
        neighborhoods[j] |= 1 << i
    balls = [neighborhoods]
    for _ in range(2):
        expanded = []
        for mask in balls[-1]:
            out = mask
            for i in range(40):
                if (mask >> i) & 1:
                    out |= neighborhoods[i]
            expanded.append(out)
        balls.append(expanded)
    radius = (3, 3, 2, 2, 2, 1, 1, 1)

    @cache
    def recurse(index, previous_index, uncovered):
        if bin(uncovered).count("1") <= 3:
            unused = tuple(i for i in range(40) if (uncovered >> i) & 1)
            return (0,) * (len(radius) - index) + unused + (0,) * (3 - len(unused))
        if index == len(radius):
            return None
        r = radius[index]
        first = previous_index if index and radius[index - 1] == r else 0
        masks = balls[r - 1]
        by_gain = sorted(range(first, 40),
                         key=lambda i: bin(masks[i] & uncovered).count("1"), reverse=True)
        gains = (bin(masks[i] & uncovered).count("1") for i in by_gain)
        if next(gains) == 0:
            return None
        upper = bin(uncovered).count("1") - 3
        upper -= sum(max(bin(mask & uncovered).count("1") for mask in balls[k - 1])
                     for k in radius[index + 1:])
        for center in by_gain:
            gain = bin(masks[center] & uncovered).count("1")
            if gain < max(1, upper):
                break
            tail = recurse(index + 1, center, uncovered & ~masks[center])
            if tail is not None:
                return (center,) + tail
        return None
    return recurse(0, 0, (1 << 40) - 1)

if __name__ == '__main__':
    for entries in combinations_with_replacement(range(34), 3):
        if any(fit(0, remaining_intervals(a, b)) is not None for a,b in combinations(entries,2)):
            continue
        answer = solve(entries)
        assert answer is not None, entries
        print(entries, answer)
