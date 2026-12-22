from functools import cache

# Use two radius-one rounds on two short paths, and two radius-zero rounds on
# the third short path. The long path loses the vertices hit across those edges.
slots = (7, 7, 5, 5, 5, 3, 1)

@cache
def fit(index, demands):
    if not any(demands):
        return ()
    if sum(demands) > sum(slots[index:]):
        return None
    for i, need in enumerate(demands):
        if need <= 0:
            continue
        new = list(demands)
        new[i] = max(0, need - slots[index])
        rest = fit(index + 1, tuple(new))
        if rest is not None:
            return (i,) + rest
    return None

def remaining_intervals(left, right):
    return ((left, 33 - left, 0) if left == right
            else (left, right - left - 1, 33 - right))

if __name__ == '__main__':
    bad = []
    for left in range(34):
        for right in range(left, 34):
            lengths = remaining_intervals(left, right)
            if fit(0, lengths) is None:
                bad.append((left, right, lengths))
    print('Attachment pairs', 34 * 35 // 2, 'infeasible', len(bad))
    print(bad[:30])
