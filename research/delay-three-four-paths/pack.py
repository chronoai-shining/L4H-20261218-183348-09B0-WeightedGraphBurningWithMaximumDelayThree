from functools import cache

def profiles(n):
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                yield a, b, c, n - a - b - c

def check(k):
    slots = tuple(1 + 2 * (remaining // 3) for remaining in reversed(range(k)))
    capacity = [0] * (len(slots) + 1)
    for index in reversed(range(len(slots))):
        capacity[index] = slots[index] + capacity[index + 1]
    @cache
    def feasible(index, demands):
        if not demands:
            return True
        if capacity[index] < sum(demands):
            return False
        size = slots[index]
        tried = set()
        for i, need in enumerate(demands):
            if need in tried:
                continue
            tried.add(need)
            updated = list(demands)
            updated[i] -= size
            if feasible(index + 1, tuple(sorted(remaining for remaining in updated if remaining > 0))):
                return True
        return False
    n = k * k // 3
    failed = [p for p in profiles(n) if not feasible(0, p)]
    return n, failed

if __name__ == "__main__":
    for k in range(4, 25):
        n, failure = check(k)
        print(k, n, len(failure), [shape[:-1] for shape in failure][:100], flush=True)
