from collections import deque
from itertools import combinations, combinations_with_replacement

from exceptional_schedules import adjacencies, solve
from pair_attachments import fit, remaining_intervals

reserved_ages = (10, 9, 8, 7, 6, 5, 2)

def part_starts(left, right):
    return (0, left + 1, right + 1)

def from_pair(attachments, i, j):
    left, right = attachments[i], attachments[j]
    assignment = fit(0, remaining_intervals(left, right))
    if assignment is None:
        return None
    starts = part_starts(left, right)
    lengths = remaining_intervals(left, right)
    ends = tuple(start + length for start, length in zip(starts, lengths))
    used = list(starts)
    sources = [0] * 11
    other, = set(range(3)) - {i, j}
    sources[10 - 4] = 34 + 2 * i
    sources[10 - 3] = 34 + 2 * j
    sources[10 - 1] = 34 + 2 * other
    sources[10 - 0] = 35 + 2 * other
    for slot, path in zip(reserved_ages, assignment):
        rad = slot // 3
        assert used[path] < ends[path]
        sources[10 - slot] = min(used[path] + rad, ends[path] - 1)
        used[path] += 2 * rad + 1
    assert all(frontier >= end for frontier, end in zip(used, ends))
    return tuple(sources)

def replay(attachments, sources):
    # This replay computes actual shortest paths in the model graph. It does
    # not use the path capacities or interval splits from the construction.
    graph = [[] for _ in range(40)]
    for a, b in adjacencies(attachments):
        graph[a].append(b)
        graph[b].append(a)
    activation = [None] * 40
    for step, source in enumerate(sources, start=1):
        pending = deque([(source, 0)])
        visited = {source}
        while pending:
            vertex, length = pending.popleft()
            arrival = step + 3 * length
            if arrival > 11:
                continue
            if activation[vertex] is None or arrival < activation[vertex]:
                activation[vertex] = arrival
            for neighbor in graph[vertex]:
                if neighbor not in visited:
                    visited.add(neighbor)
                    pending.append((neighbor, length + 1))
    return all(time is not None and time <= 11 for time in activation)

if __name__ == '__main__':
    by_pair = 0
    by_search = 0
    for profile in combinations_with_replacement(range(34), 3):
        candidates = (from_pair(profile, i, j) for i, j in combinations(range(3), 2))
        witness = next((result for result in candidates if result is not None), None)
        if witness is not None:
            by_pair += 1
        else:
            witness = solve(profile)
            by_search += 1
        assert witness is not None and len(witness) == 11, profile
        assert replay(profile, witness), (profile, witness)
    print('Verified by shortest-path replay', by_pair + by_search)
    print('Two-attachment construction', by_pair)
    print('Direct schedules', by_search)
