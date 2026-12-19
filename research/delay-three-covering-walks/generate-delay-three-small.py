from itertools import combinations_with_replacement
from pathlib import Path
import sys


PROFILES = ((2, 2, 8), (2, 5, 5))


def pack(values, radix):
    return sum(value * radix**index for index, value in enumerate(values))


def certificate(profile, start, contact):
    nodes = [(side, i) for side, size in enumerate(profile) for i in range(size)]
    neighbors = [{v} for v in range(len(nodes))]
    for v, (side, index) in enumerate(nodes[:-1]):
        if nodes[v + 1] == (side, index + 1):
            neighbors[v].add(v + 1)
            neighbors[v + 1].add(v)
    neighbors[start].add(contact)
    neighbors[contact].add(start)
    vertices = set(range(len(nodes)))
    for older in combinations_with_replacement(range(len(nodes)), 3):
        uncovered = vertices.difference(*(neighbors[v] for v in older))
        if len(uncovered) <= 3:
            newer = sorted(uncovered) + [0] * (3 - len(uncovered))
            calendar = (*newer, *older)
            ages = [next(age for age, v in enumerate(calendar)
                         if (target == v if age < 3 else target in neighbors[v]))
                    for target in range(len(nodes))]
            centers = [3 * nodes[v][1] + nodes[v][0] for v in calendar]
            return pack(centers, 36), pack(ages, 6)
    raise ValueError((profile, start, contact))


def main(destination):
    out = ['import Mathlib', 'namespace DelayThreeCross', 'namespace SmallOrders',
           'def pathSizes (p : Fin 2) : Fin 3 → Nat := if p = 0 then ![2,2,8] else ![2,5,5]',
           'def smallCalendars : Array (Array (Array (Nat × Nat))) := #[']
    rows = []
    for profile in PROFILES:
        lines = []
        for start in range(profile[0]):
            entries = [str(certificate(profile, start, y)) for y in range(profile[0], sum(profile))]
            lines.append('    #[' + ', '.join(entries) + ']')
        rows.append('  #[\n' + ',\n'.join(lines) + '\n  ]')
    out.extend([',\n'.join(rows), ']', 'end SmallOrders', 'end DelayThreeCross'])
    Path(destination).write_text('\n\n'.join(out) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
