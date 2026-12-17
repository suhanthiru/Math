"""Small, independent checks of the integer steps in five-lists.md."""
from itertools import combinations, product


def triple(x, y, z):
    # Bondy, Shen, Thomasse and Thomassen on the complement.
    a, b, c = x*y-30, x*z-30, y*z-30
    return (min(a, b, c) > 0 and a*b > 30*x*x
            and a*c > 30*y*y and b*c > 30*z*z)


def main():
    if not __debug__:
        raise ValueError("Enable assertions")
    four = 0
    for loss in product(range(9), repeat=4):
        if not ((sum(loss) <= 7 and max(loss) <= 6) or
                (sum(loss) == 8 and max(loss) <= 5)):
            continue
        sizes = [15-x for x in loss]
        pairs = [a*b for a, b in combinations(sizes, 2)]
        a, b, c, d = sorted(sizes)
        value = a*b*c*d-30*sum(pairs)+2700+60*d
        assert min(pairs) > 30 and value > 0, loss
        four += 1
    forced = set()
    for u, v, w in product(range(9), range(16), range(16)):
        if 2*u+v+w <= 8 and not triple(8-u, 15-v, 15-w):
            forced.add((u, 2*u+v+w))
    assert forced == {(0, 8), (4, 8)}, forced
    assert 30 % 4 != 0
    assert min(6*(x+y)-x*y for x, y in product(range(6), repeat=2)
               if x+y >= 8) == 32
    assert 2*10*30 == 8*75 and 7*10 < 75
    print("Four-list certificates", four, "boundary", sorted(forced))


if __name__ == "__main__":
    main()
