from functools import cache
from pathlib import Path

from pack import profiles

slots = tuple(1 + 2 * (j // 3) for j in range(11))

@cache
def assign(remaining, demands):
    if not any(demands):
        return 0
    if sum(demands) > sum(slots[:remaining]):
        return None
    age = remaining - 1
    for path, size in enumerate(demands):
        if size == 0:
            continue
        changed = list(demands)
        changed[path] = max(0, size - slots[age])
        witness = assign(age, tuple(changed))
        if witness is not None:
            return witness + path * 4 ** age
    return None

def check(code, profile):
    coverage = [0] * 4
    for age, radius in enumerate(slots):
        path = code // 4 ** age % 4
        coverage[path] += radius
    return all(required <= actual for required, actual in zip(profile, coverage))

if __name__ == '__main__':
    table = [0] * (11 * 14 * 20)
    failure = []
    for profile in profiles(40):
        a, b, c, _ = profile
        code = assign(11, profile)
        if code is None:
            failure.append(profile)
            continue
        assert check(code, profile)
        table[(a * 14 + b) * 20 + c] = code
    assert failure == [(2, 2, 2, 34)]
    below = assign(11, (2, 2, 2, 33))
    assert below is not None and check(below, (2, 2, 2, 33))
    formatted = ',\n'.join('  ' + ', '.join(map(str, table[i:i + 16]))
                           for i in range(0, len(table), 16))
    Path('FourPathPackingData.lean').write_text(
        'namespace YuFourPaths\n\ndef packingData : Array Nat := #[\n' +
        formatted + '\n]\n\ndef belowException : Nat := ' + str(below) +
        '\n\nend YuFourPaths\n')
    print('Order-40 profiles', sum(1 for _ in profiles(40)),
          'exception', failure[0], 'order-39 witness', below)
