"""Check the sharp rank conditions in greedy.md by symbolic prefix sums."""
from itertools import accumulate
from functools import lru_cache

ORDER = 'ABBACDCDDC'
POSITIONS = {i: [t for t, c in enumerate(ORDER) if i == c] for i in 'ABCD'}


def prefix(plus=(), minus=()):
    """Coefficient prefixes in a linear form on decreasing nonnegative values."""
    coefficients = [0] * 10
    for r in plus:
        coefficients[r-1] += 1
    for r in minus:
        coefficients[r-1] -= 1
    return tuple(accumulate(coefficients))


TARGETS = {
    'A': set(),
    'B': {prefix((2, 3), (1,))},
    'C': {prefix((5, 7, 10), (1,))},
    'D': {prefix((p, 8, 9), (1, p+1)) for p in range(2, 7)}
}


def sequences(agent, remaining=tuple(range(1, 11)), choices=()):
    """Other agents may take any remaining rank. The observer always takes the first."""
    if not remaining:
        yield choices
        return
    m = 1 if ORDER[len(choices)] == agent else len(remaining)
    for j in range(m):
        yield from sequences(agent, remaining[:j] + remaining[j+1:], choices + (remaining[j],))


@lru_cache(None)
def residuals(observer, bundle):
    return {tuple(sorted(bundle[:k] + bundle[k+1:])) for k in range(len(bundle))}


def check(i):
    count = 0
    forms = set()
    for s in sequences(i):
        count += 1
        own = tuple(s[t] for t in POSITIONS[i])
        for j in POSITIONS:
            if j != i:
                bundle = tuple(s[t] for t in POSITIONS[j])
                for other in residuals(i, bundle):
                    forms.add((own, other))
    diffs = {prefix(own, other) for own, other in forms}
    if not TARGETS[i] <= diffs:
        raise ValueError('missing sharpness example')
    for d in diffs:
        if not any(all(x >= y for x, y in zip(d, base)) for base in TARGETS[i] | {prefix()}):
            raise ValueError((i, d))
    print(i, count, 'orders,', len(diffs), 'distinct forms, all covered and targets attained')


if __name__ == '__main__':
    for i in POSITIONS:
        check(i)
