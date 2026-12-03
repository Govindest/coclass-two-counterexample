"""Small exact checks of the paper's split and nonsplit coordinate extensions."""

from itertools import product
from math import comb


def check(p, h, r, twist):
    d, period = p**h + 1, p**r
    zero_vector = (0,) * d
    a = zero_vector, 1
    b = (1,) + (0,) * (d - 1), 0
    identity = zero_vector, 0
    basis = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    actions = [[comb(k, j) % p if j <= k else 0 for j in range(d)]
               for k in range(period)]

    def act(k, v):
        return tuple(sum(actions[k][j] * v[i-j] for j in range(i+1)) % p
                     for i in range(d))

    def mul(x, y):
        v, k = x
        w, l = y
        carry, right = divmod(k+l, period)
        q = tuple((x+y) % p for x, y in zip(v, act(k, w)))
        return q[:-1] + ((q[-1] + carry * twist) % p,), right

    def inverse(x):
        v, k = x
        ki = (-k) % period
        w = act(ki, tuple(-c for c in v))
        return w[:-1] + ((w[-1] - twist * int(k != 0)) % p,), ki

    def power(x, n):
        acc = identity
        for _ in range(n):
            acc = mul(acc, x)
        return acc

    def comm(x, y):
        return mul(mul(x, y), inverse(mul(y, x)))

    elements = [(v, k) for v in product(range(p), repeat=d)
                for k in range(period)]
    generators = (a, b)
    for x in elements:
        assert mul(x, inverse(x)) == identity
    center = {x for x in elements if all(comm(x, y) == identity for y in generators)}
    second = {x for x in elements if all(comm(x, y) in center for y in generators)}
    frattini = {x for x in elements if x[0][0] == 0 and x[1] % p == 0}
    for x in elements:
        assert power(x, p) in frattini
    assert all(comm(a, (v, 0)) in frattini for v in basis)
    fw = (power(a, p),) + tuple((v, 0) for v in basis[1:])
    center_frattini = {x for x in frattini if all(comm(x, y) == identity for y in fw)}
    # For each x that fails to centralize the center, usually a generator is a witness.
    zfw = (power(a, p**h),) + tuple((v, 0) for v in basis[-p:])
    assert set(zfw) <= center_frattini
    for x in elements:
        assert all(comm(x, y) == identity for y in zfw) == (x in frattini)
    assert len(second) == p * p * len(center)
    omega1_in_gamma3 = all(x[1] == 0 and x[0][:2] == (0, 0)
                           for x in second if power(x, p) == identity)
    assert omega1_in_gamma3 == (twist != 0 and p**h > 2)
    assert power(a, period) == (basis[-1], 0) if twist else power(a, period) == identity
    print(f"p={p}, h={h}, r={r}, twist={twist}: {len(elements)} elements, "
          f"centers {len(center)}/{len(second)}, inclusion {omega1_in_gamma3}")


if __name__ == "__main__":
    for parameters in [(2, 1, 2), (2, 1, 3), (2, 2, 3), (3, 1, 2), (3, 1, 3)]:
        for twist in (0, 1):
            check(*parameters, twist)
