#!/usr/bin/env python3
"""Finite computations accompanying the theorem on additive polynomial images.

Python 3.8 or later, standard library only. All inputs are built here.
The first group checks specific algebraic identities from the proof.
The second group compares finite computations on Laurent coefficients.
No computation establishes the general theorem or its logical hypotheses.
"""

import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product, zip_longest
from math import gcd

if not __debug__:
    sys.exit("Run without optimization. These checks require assertions.")


# Weighted right inverses. A sparse Laurent polynomial has exponent pairs
# in lexicographic Z^2. Embed its valuation (a,b) as (a,0,b) in Z^3.


def plus(x, y):
    return tuple(i + j for i, j in zip(x, y))


def minus(x, y):
    return tuple(i - j for i, j in zip(x, y))


def times(n, x):
    return tuple(n * i for i in x)


def val(c):
    assert c
    a, b = min(c)
    return a, 0, b


def polyadd(p, *terms):
    out = {}
    for f in terms:
        for i, c in f.items():
            out[i] = (out.get(i, 0) + c) % p
    return {i: x for i, x in out.items() if x}


def polytimes(x, y, p):
    return polyadd(p, *({plus(i, j): a * b} for i, a in x.items() for j, b in y.items()))


def neg(x, p):
    return {i: -a % p for i, a in x.items()}


def equal_row_weights(A, gamma, beta, p):
    """For each possible tied leading value, enumerate all residue row
    combinations. Gamma=Z x Z embeds as (a,0,b) in lex Z^3."""
    for cls in {g[1] for g in beta}:
        indices = [i for i, b in enumerate(beta) if b[1] == cls]
        for a in product(range(p), repeat=len(indices)):
            if not any(a):
                continue
            row = [0] * len(gamma)
            for i, c in zip(indices, a):
                for j, x in enumerate(A[i]):
                    if not x:
                        continue
                    level = plus(val(x), gamma[j])
                    assert level >= beta[i]
                    if level == beta[i]:
                        row[j] = (row[j] + c * x[min(x)]) % p
            if not any(row):
                return False
    return True


def right_inverse(A, gamma, beta, p):
    """Test both directions with *all* two-column minors over the group
    algebra. Also detect ordinary row rank two."""
    count = 0
    rank_two = False
    for j, k in combinations(range(len(gamma)), 2):
        a, b = A[0][j], A[0][k]
        c, d = A[1][j], A[1][k]
        det = polyadd(p, polytimes(a, d, p), neg(polytimes(b, c, p), p))
        lower = minus(plus(*beta), plus(gamma[j], gamma[k]))
        if not det:
            continue
        rank_two = True
        assert val(det) >= lower
        adj = [[d, neg(b, p)], [neg(c, p), a]]
        for i, r in product(range(2), repeat=2):
            entry = polyadd(
                p, polytimes(A[i][j], adj[0][r], p), polytimes(A[i][k], adj[1][r], p)
            )
            assert entry == (det if i == r else {})
        ok = all(
            not x or minus(val(x), val(det)) >= minus(gamma[h], beta[i])
            for h, rr in zip((j, k), adj)
            for i, x in enumerate(rr)
        )
        assert ok == (val(det) == lower)
        count += ok
    return count, rank_two


def matrix_checks():
    total = good = mixed = bad = ordinary = 0
    for p in [2, 3, 5]:
        # Entries with a tie, a later leading term, and zero. Some
        # external classes do not occur among the possible columns.
        for classes in [
            (0, 0, 0),
            (0, 1, p),
            (1, p, p * p),
            (-1, -p, -p * p),
            (1, 1, p),
            (-1, 0, -p),
            (1, 0, 0),
        ]:
            gamma = [(i - 1, n, 2 - 3 * i) for i, n in enumerate(classes)]
            beta = [times(p, x) for x in gamma[:2]]
            entries = []
            for i in range(2):
                for j in range(3):
                    a, b, c = minus(beta[i], gamma[j])
                    first = (a + (b > 0), c)
                    # If b is nonzero this exponent lies strictly above the cut.
                    later = plus(first, (0, 1))
                    entries.append(
                        [{}, {later: 1}] + [{first: x, later: 1} for x in range(1, p)]
                    )
            # Exhaust p=2,3. For p=5 use all nonzero leading coefficients,
            # or entries all drawn from zero/late/lead-one.
            tests = (
                [entries] if p != 5 else [[e[:3] for e in entries], [e[2:] for e in entries]]
            )
            for block, test in enumerate(tests):
                for data in product(*test):
                    # The two quinary lists share exactly this matrix.
                    if block and all(x == options[2] for x, options in zip(data, entries)):
                        continue
                    A = data[:3], data[3:]
                    sep = equal_row_weights(A, gamma, beta, p)
                    count, rank_two = right_inverse(A, gamma, beta, p)
                    assert sep == bool(count)
                    good += sep
                    total += 1
                    mixed += sep and classes != (0, 0, 0)
                    bad += not sep and all(any(r) for r in A)
                    ordinary += rank_two and not sep
    assert (total, good, mixed, bad, ordinary) == (67543, 28396, 21124, 37516, 36424)
    print(
        "Weighted pivots:",
        total,
        "distinct matrices,",
        good,
        "separated,",
        mixed,
        "separated with external weights",
    )
    print(
        "Failed separation:", bad, "with two nonzero rows, including", ordinary, "of rank two"
    )


def vp(x):
    return (x & -x).bit_length() - 1 if x else float("inf")


def mult(x, y, N):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
    return z & ((1 << N) - 1)


def lifts():
    # Over F_2[T]/T^N test x^{[2]}=c+A*x, including every residue solution.
    # For invertible A, lifts of each residue solution to fixed c are unique.
    N = 5
    elems = range(1 << N)
    prod = [[mult(x, y, N) for x in elems] for y in elems]

    def mat(M, x):
        return tuple(prod[a][x[0]] ^ prod[b][x[1]] for a, b in M)

    def add(x, y):
        return x[0] ^ y[0], x[1] ^ y[1]

    def square(x):
        return prod[x[0]][x[0]], prod[x[1]][x[1]]

    def order(x):
        return min(map(vp, x))

    count = steps = 0
    for a, b, c, d in product(range(4), repeat=4):
        det = prod[a][d] ^ prod[b][c]
        if not det & 1:
            continue
        (s,) = [u for u in elems if prod[u][det] == 1]
        A = ((a, b), (c, d))
        J = ((prod[d][s], prod[b][s]), (prod[c][s], prod[a][s]))

        def image(x, A=A):
            return add(square(x), mat(A, x))

        observed = set()
        for x in product(elems, repeat=2):
            assert mat(A, mat(J, x)) == x
            rhs = image(x)
            y = tuple(v & 1 for v in x)
            key = rhs, y
            assert key not in observed
            observed.add(key)
            # Correct rather than enumerate the remaining coefficients.
            err = add(image(y), rhs)
            assert order(err) > 0
            z = (0, 0)
            prev = 0
            for _ in range(N + 1):
                new = mat(J, add(err, square(z)))
                if new == z:
                    break
                step = order(add(new, z))
                assert step > prev and step >= 2 * prev
                prev = step
                z = new
                steps += 1
            else:
                raise AssertionError("iteration failed in the finite quotient")
            assert add(y, z) == x
            count += 1
        required = {
            (r, x)
            for r in product(elems, repeat=2)
            for x in product(range(2), repeat=2)
            if not any(v & 1 for v in add(image(x), r))
        }
        assert observed == required
    # Failure controls: no residue solution for z^2-z=1; derivative zero
    # for z^2=T, so a solution mod T need not lift mod T^2.
    assert all((x * x - x - 1) % 2 for x in range(2))
    assert all(mult(x, x, 2) != 2 for x in range(4))
    assert (count, steps) == (98304, 263808)
    print(
        "Residue lifting:",
        count,
        "lifts,",
        steps,
        "strict correction steps, 2 rejection controls",
    )


def frobenius_checks():
    # A separated basis over F_p((t^p)) consisting of t^j for j<p.
    # Allow repeated valuations before changing the coefficient basis.
    # Model the two residue directions 1 and s^p in the field F_p(s).
    # Distinct s-powers provide separated K-directions of equal weight.
    count = 0
    for p, n in [(2, 5), (3, 3), (5, 2)]:
        for coeff in product(range(p), repeat=2 * n):
            a, b = coeff[:n], coeff[n:]

            def valuation(f):
                return next((i for i, x in enumerate(f) if x), float("inf"))

            # z0=1+s, z1=1+2s in F_p(s), determinant 1, also for p=2.
            vals = [min(valuation(a), valuation(b))]
            for j in range(p):
                x, y = a[j::p], b[j::p]
                at = [((u + v) % p, (u + 2 * v) % p) for u, v in zip(x, y)]
                first = next((i for i, w in enumerate(at) if any(w)), None)
                if first is not None:
                    vals.append(j + p * first)
            assert min(vals[1:], default=float("inf")) == vals[0]
            count += 1
        # Without preservation of independence: adjoining a pth root of t
        # makes 1 and t^(1/p) separated but their pth powers dependent.
        # Represent t as u^p. Before taking powers, the supports of
        # a(t) and u*b(t) are disjoint. Afterwards (-t)*1+t=0.
        for coeff in product(range(p), repeat=4):
            a, b = coeff[:2], coeff[2:]
            left = {(p * i, 0): x for i, x in enumerate(a) if x}
            right = {(p * i + 1, 0): x for i, x in enumerate(b) if x}
            merged = polyadd(p, left, right)
            assert len(merged) == len(left) + len(right)
        u = {(1, 0): 1}
        power = {(0, 0): 1}
        for _ in range(p):
            power = polytimes(power, u, p)
        assert power and not polyadd(p, power, {(p, 0): -1})
    assert count == 2378
    print("Frobenius leading terms:", count, "pairs of coefficient jets")


def semilinear():
    """Check the semilinear fixed-vector bound over two quadratic fields.
    Use u^2=u+1 at 2, u^2=2 at 3, with a+bu encoded as a+p*b."""
    total = maximum = 0
    for p in (2, 3):
        field = range(p * p)
        plus = [
            [(i % p + j % p) % p + p * ((i // p + j // p) % p) for i in field] for j in field
        ]

        def mul(i, j, p=p):
            a, b = i % p, i // p
            c, d = j % p, j // p
            return (a * c + (p - 1) * b * d) % p + p * ((a * d + b * c + (p == 2) * b * d) % p)

        tb = [[mul(i, j) for j in field] for i in field]
        assert all(len(set(tb[i])) == p * p for i in field if i)
        F = [tb[tb[x][x]][x if p == 3 else 1] for x in field]
        assert [x for x in field if F[x] == x] == list(range(p))
        for a, b, c, d in product(field, repeat=4):
            fixed = [
                (x, y)
                for x, y in product(field, repeat=2)
                if plus[tb[a][F[x]]][tb[b][F[y]]] == x and plus[tb[c][F[x]]][tb[d][F[y]]] == y
            ]
            assert len(fixed) in (1, p, p * p)
            if len(fixed) == p * p:
                x, y = fixed[1]
                # Spanning two scalar directions over the larger field.
                assert any(tb[x][v] != tb[y][u] for u, v in fixed)
            maximum += len(fixed) == p * p
            total += 1
    assert (total, maximum) == (6817, 150)
    print(
        "Semilinear fixed spaces:",
        total,
        "matrices over F4 and F9,",
        maximum,
        "attain the bound",
    )


def odd_lifts():
    # Test the sign of the residual correction in odd characteristic
    # for y^p=c+A*y, A a unit. Work in F_p[t]/t^5.
    cases = 0
    N = 5
    for p in (3, 5):

        def frob(x, p=p):
            return tuple(x[i // p] if i % p == 0 else 0 for i in range(N))

        def add(x, y, scale=1, p=p):
            return tuple((a + scale * b) % p for a, b in zip(x, y))

        for a, b in product(range(1, p), range(p)):

            def apply(x, a=a, b=b, p=p):
                return tuple((a * x[i] + (b * x[i - 1] if i else 0)) % p for i in range(N))

            def solve(x, a=a, b=b, p=p):
                y = []
                for c in x:
                    y.append((c - (b * y[-1] if y else 0)) * pow(a, -1, p) % p)
                return tuple(y)

            for x in product(range(p), repeat=N):
                y = (x[0],) + (0,) * (N - 1)
                c = add(frob(x), apply(x), -1)
                e = add(add(frob(y), c, -1), apply(y), -1)
                assert not e[0]
                z = (0,) * N
                for _ in range(3):
                    z = solve(add(e, frob(z)))
                assert add(y, z) == x
                cases += 1
    assert cases == 63958
    print("Odd characteristic:", cases, "signed corrections")


def contractions():
    """All strict self-contractions of the four elements modulo t^2."""
    jets = range(4)
    count = 0
    for f in product(jets, repeat=4):
        if all(vp(f[x] ^ f[y]) > vp(x ^ y) for x, y in combinations(jets, 2)):
            assert sum(f[x] == x for x in jets) == 1
            count += 1
    assert count == 8
    print("Strict contractions:", count, "maps, each with one fixed point")


def mixed_lifts():
    """A rectangular correction with base and non-base weights.

    Work modulo t^N and embed k in (k,0) in the lexicographically ordered
    group Z^2. The weights of the three columns are (0,0), (0,1), (0,p).
    For A = [[1,1,1],[t,t,1]], take J with image in z=(u,v,v). Then
    A z=(u+2v,tu+(1+t)v). Check all corrections with u,v in (t).
    """
    count = rejected = 0
    for p, N in ((2, 7), (3, 5), (5, 4)):
        n, bad = rectangular_case(p, N)
        count += n
        rejected += bad
    assert (count, rejected) == (106000, 97800)
    print("Rectangular lifts:", count, "cases,", rejected, "reversed signs rejected")


def rectangular_case(p, N):
    count = rejected = 0
    # A series is a base-p integer, with constant coefficient first.
    size = p**N
    jets = range(size)
    ideal = range(0, size, p)

    def digits(x):
        return tuple(x // p**i % p for i in range(N))

    def pack(a):
        return sum((v % p) * p**i for i, v in enumerate(a))

    def multiply(a, b):
        return tuple(sum(a[j] * b[i - j] for j in range(i + 1)) % p for i in range(N))

    F, shift, neg, geometric, ord_t = [], [], [], [], []
    for x in jets:
        a = digits(x)
        f = a
        for _ in range(1, p):
            f = multiply(f, a)
        F.append(pack(f))
        shift.append(p * x % size)
        neg.append(pack(-v for v in a))
        geometric.append(pack(sum(a[: i + 1]) for i in range(N)))
        ord_t.append(next((i for i, c in enumerate(a) if c), float("inf")))
    # Addition by coefficient, without carries. Build successively by length.
    sums = [[0]]
    for i in range(N):
        n = p**i
        sums = [
            [n * ((a + b) % p) + v for b in range(p) for v in row]
            for a in range(p)
            for row in sums
        ]

    def sub(x, y):
        return sums[x][neg[y]]

    def image(x, y):
        # (x^p,y^p) - A(x,y,y)
        return sub(F[x], sums[x][sums[y][y]]), sub(F[y], sums[shift[sums[x][y]]][y])

    def correction(r, s):
        v = geometric[sub(s, shift[r])]
        u = sub(r, sums[v][v])
        assert (sums[u][sums[v][v]], sums[shift[sums[u][v]]][v]) == (r, s)
        return u, v

    def weight(u, v):
        return min((ord_t[u], 0), (ord_t[v], -p))

    for b in range(p):
        base = image(b, 0)
        seen = set()
        for u, v in product(ideal, repeat=2):
            c = image(sums[b][u], v)
            e = sub(base[0], c[0]), sub(base[1], c[1])
            assert e not in seen and e[0] % p == e[1] % p == 0
            seen.add(e)
            x = y = 0
            previous = (0, 0)
            for _ in range(N + 1):
                xx, yy = correction(sums[e[0]][F[x]], sums[e[1]][F[y]])
                if (x, y) == (xx, yy):
                    break
                delta = weight(sub(xx, x), sub(yy, y))
                assert delta > previous and delta >= times(p, previous)
                previous = delta
                x, y = xx, yy
            else:
                raise AssertionError("correction did not stabilize")
            assert (x, y) == (u, v)
            # Negating the residual negates its solution by additivity.
            wrong = image(sub(b, x), neg[y]) != c
            assert wrong == (p != 2 and any(e))
            rejected += wrong
            count += 1
        assert len(seen) == len(ideal) ** 2
    return count, rejected


def common_witness():
    """Enumerate two outputs on the same binary input triple.

    In R=F_2[t]/(t^N), for u=t or t+t^2, observe x^2+u y^2 and
    z^2+(u+u^2)y^2. The sum is (x+z+uy)^2. The converse uses the
    expansion of any a as x^2+u y^2. Track the actual admissible y's.
    """
    checks = joint = 0
    # At level N use all attainable residues at level N-1. If no exact
    # hit is possible modulo t^N, the earlier best precision is unchanged.
    best = {2: [0], 6: [0]}
    for N in range(1, 10):
        ring = range(1 << N)
        squares = {mult(x, x, N) for x in ring}
        for unit_parameter in (2, 6):
            u = unit_parameter & ((1 << N) - 1)

            def fibers(c, ring=ring, N=N, squares=squares):
                masks = [0] * len(ring)
                for y in ring:
                    shift = mult(c, mult(y, y, N), N)
                    for s in squares:
                        masks[shift ^ s] |= 1 << y
                assert all(masks)
                return masks

            left, right = fibers(u), fibers(u ^ mult(u, u, N))
            old = best[unit_parameter]
            half = 1 << (N - 1)
            current = []
            odd_mask = sum(1 << i for i in range(1, N, 2))
            for a, d in product(ring, repeat=2):
                ok = bool(left[a] & right[d])
                assert ok == ((a ^ d) in squares)
                achieved = N if ok else old[(a % half) * half + d % half]
                assert achieved == min(N, vp((a ^ d) & odd_mask))
                current.append(achieved)
                checks += 1
                joint += ok
            best[unit_parameter] = current
            if N >= 2:
                assert not (left[0] & right[2])
    assert (checks, joint) == (699048, 46808)
    print("Shared-input tests:", checks, "output pairs,", joint, "jointly attainable")


# Exact arithmetic for the auxiliary additive systems. A polynomial is a
# tuple of coefficients in ascending order, with no trailing zeros.
def rational_functions(p):
    """Return a small field class for F_p(t), with reduced fractions."""

    def trim(coeff):
        a = list(coeff)
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def padd(a, b):
        return trim((x + y) % p for x, y in zip_longest(a, b, fillvalue=0))

    def pmul(a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return trim(u % p for u in out)

    def divide(a, b):
        if not b:
            raise ZeroDivisionError
        r, q = list(a), [0] * max(0, len(a) - len(b) + 1)
        inv = pow(b[-1], -1, p)
        while len(r) >= len(b):
            j = len(r) - len(b)
            c = q[j] = r[-1] * inv % p
            for i, v in enumerate(b):
                r[i + j] = (r[i + j] - c * v) % p
            while r and not r[-1]:
                r.pop()
        return tuple(q), tuple(r)

    class Rational:
        __slots__ = ("denom", "numer")

        def __init__(self, n=0, d=(1,)):
            if isinstance(n, Rational):
                self.numer, self.denom = n.numer, n.denom
                return
            if isinstance(n, int):
                n = trim((n % p,))
            if not d:
                raise ZeroDivisionError
            if not n:
                self.numer, self.denom = (), (1,)
                return
            a, b = n, d
            while b:
                a, b = b, divide(a, b)[1]
            n, r = divide(n, a)
            d, s = divide(d, a)
            assert not r and not s
            inv = pow(d[-1], -1, p)
            self.numer = tuple(inv * x % p for x in n)
            self.denom = tuple(inv * x % p for x in d)

        def __bool__(self):
            return bool(self.numer)

        def __add__(self, other):
            y = Rational(other)
            return Rational(
                padd(pmul(self.numer, y.denom), pmul(y.numer, self.denom)),
                pmul(self.denom, y.denom),
            )

        __radd__ = __add__

        def __neg__(self):
            return Rational(tuple(-x % p for x in self.numer), self.denom)

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return (-self) + other

        def __mul__(self, other):
            y = Rational(other)
            return Rational(pmul(self.numer, y.numer), pmul(self.denom, y.denom))

        __rmul__ = __mul__

        def __truediv__(self, other):
            y = Rational(other)
            return Rational(pmul(self.numer, y.denom), pmul(self.denom, y.numer))

        def __rtruediv__(self, other):
            return Rational(other) / self

        def __pow__(self, n):
            if n < 0:
                return (1 / self) ** (-n)
            x, y = self, Rational(1)
            while n:
                if n & 1:
                    y *= x
                n //= 2
                if n:
                    x *= x
            return y

        def sections(self, q):
            # f/g = (f g^(q-1))/g^q. Split the numerator by exponent mod q.
            top = self.numer
            for _ in range(q - 1):
                top = pmul(top, self.denom)
            return [Rational(trim(top[i::q]), self.denom) for i in range(q)]

    Rational.zero, Rational.one = Rational(0), Rational(1)
    return Rational


def inverse_or_relation(columns, zero, one):
    """Return either a nontrivial column dependence or a left inverse."""
    pivots = {}
    n = len(columns)
    for col, data in enumerate(columns):
        a, b = list(data), [zero] * n
        b[col] = one
        for j, (v, w) in pivots.items():
            s = a[j]
            if s:
                a = [x - s * y for x, y in zip(a, v)]
                b = [x - s * y for x, y in zip(b, w)]
        j = next((i for i, c in enumerate(a) if c), None)
        if j is None:
            return b, None
        s = a[j]
        pivots[j] = ([x / s for x in a], [x / s for x in b])
    # At each pivot coordinate j, the input contributes to the coefficient
    # of the normalized pivot by its residual value after earlier reductions.
    rows = [[zero] * len(columns[0]) for _ in columns]
    for i in range(len(columns[0])):
        a = [zero] * len(columns[0])
        a[i] = one
        for j, (v, w) in pivots.items():
            s = a[j]
            if s:
                a = [x - s * y for x, y in zip(a, v)]
                for k, y in enumerate(w):
                    rows[k][i] += s * y
    return None, rows


def ordpoly(poly):
    return next(i for i, x in enumerate(poly) if x)


def order(x):
    assert x
    return ordpoly(x.numer) - ordpoly(x.denom)


def coefficients(x, end, p):
    """Sparse Laurent coefficients at exponents strictly less than end."""
    if not x or order(x) >= end:
        return {}
    d = ordpoly(x.denom)
    den = {i - d: int(b) % p for i, b in enumerate(x.denom) if b}
    inv = pow(den.pop(0), -1, p)
    out = {}
    for j in range(order(x), end):
        a = x.numer[j + d] if 0 <= j + d < len(x.numer) else 0
        a -= sum(b * out.get(j - i, 0) for i, b in den.items())
        a = a * inv % p
        if a:
            out[j] = a
    return out


def insert(d, key, coeff, zero):
    if coeff:
        d[key] = d.get(key, zero) + coeff
        if not d[key]:
            del d[key]


def reduce_vector(v, basis, p, extend):
    """Sparse Gaussian elimination over the prime field."""
    while v:
        i = min(v)
        if i not in basis:
            if extend:
                u = pow(v[i], -1, p)
                basis[i] = {k: u * x % p for k, x in v.items()}
            return False
        c = v[i]
        for k, x in basis[i].items():
            a = (v.get(k, 0) - c * x) % p
            if a:
                v[k] = a
            elif k in v:
                del v[k]
    return True


class Additive:
    """Eliminate selected systems of additive equations with rational data.

    Row (terms,b) encodes sum a[j,h] x_j^(p^h) = b, with variables
    ranging over Laurent series. Only the listed test instances are checked.
    """

    def __init__(self, p):
        self.p = p
        self.F = rational_functions(p)
        self.t = self.F((0, 1))
        self.zero, self.one = self.F.zero, self.F.one

    def sections(self, x, q):
        return self.F(x).sections(q)

    def _linear(self, cols):
        rel, left = inverse_or_relation(cols, self.zero, self.one)
        if rel is not None:
            for r in zip(*cols):
                assert not sum((x * y for x, y in zip(rel, r)), self.zero)
        else:
            for i, r in enumerate(left):
                for j, v in enumerate(cols):
                    assert not (
                        sum((x * y for x, y in zip(r, v)), self.zero) - self.F(int(i == j))
                    )
        return rel, left

    def solve(self, eqs):
        p, t, Z = self.p, self.t, self.zero
        A = [{k: self.F(a) for k, a in row.items() if self.F(a)} for row, _ in eqs]
        if any(
            not isinstance(j, int) or not isinstance(l, int) or l < 0
            for row in A
            for (j, l) in row
        ):
            raise ValueError("keys (variable number, nonnegative Frobenius height)")
        b = [self.F(s) for _, s in eqs]
        self.stats = stats = {"splits": 0, "shears": 0, "zero_rows": 0}

        def variables():
            return sorted({j for r in A for j, l in r})

        # Split a row with vanishing linear part into p sections.
        while True:
            for i in reversed(range(len(A))):
                if not A[i]:
                    stats["zero_rows"] += 1
                    if b[i]:
                        return False
                    A.pop(i)
                    b.pop(i)
            if not A:
                return True
            vs = variables()
            dep, Jt = self._linear([[r.get((j, 0), Z) for j in vs] for r in A])
            if dep is None:
                break
            pivot = max(
                (i for i, d in enumerate(dep) if d), key=lambda i: max(l for j, l in A[i])
            )
            h = max(l for j, l in A[pivot])
            combo = {}
            for i, d in enumerate(dep):
                if d:
                    for k, a in A[i].items():
                        insert(combo, k, d * a, Z)
            rhs = sum((d * x for d, x in zip(dep, b)), Z)
            A.pop(pivot)
            b.pop(pivot)
            if not combo:
                if rhs:
                    return False
                continue
            assert all(1 <= l <= h for j, l in combo)
            split = [{} for _ in range(p)]
            for (j, l), a in combo.items():
                for k, c in enumerate(self.sections(a, p)):
                    insert(split[k], (j, l - 1), c, Z)
            A.extend(split)
            b.extend(self.sections(rhs, p))
            stats["splits"] += 1

        # A relation among leading powers gives a triangular substitution.
        while True:
            vs = variables()
            r = {j: max(l for row in A for i, l in row if i == j) for j in vs}
            q = {j: p ** r[j] for j in vs}
            Q = max(q.values())
            keys = [(j, s) for j in vs for s in range(Q // q[j])]
            columns = [
                [
                    x
                    for row in A
                    for x in self.sections(t ** (q[j] * s) * row.get((j, r[j]), Z), Q)
                ]
                for j, s in keys
            ]
            rel, E = self._linear(columns)
            if rel is None:
                break
            z = {j: Z for j in vs}
            for (j, s), v in zip(keys, rel):
                if v:
                    z[j] += t**s * v ** (Q // q[j])
            pivot = max((j for j in vs if z[j]), key=r.get)
            for i, row in enumerate(A):
                replacement = {k: a for k, a in row.items() if k[0] != pivot}
                for (j, l), a in row.items():
                    if z[j]:
                        insert(
                            replacement, (pivot, l + r[pivot] - r[j]), a * z[j] ** (p**l), Z
                        )
                assert all(l < r[pivot] for j, l in replacement if j == pivot)
                A[i] = replacement
            stats["shears"] += 1

        # Recompute the derivative right inverse in the current coordinates.
        rel, Jt = self._linear([[row.get((j, 0), Z) for j in vs] for row in A])
        assert rel is None
        H = max(
            [1]
            + [
                -order(x)
                for r0 in E + Jt + [b] + [list(row.values()) for row in A]
                for x in r0
                if x
            ]
        )
        # For leading order N = min_j q_j v(x_j), the inverse E
        # bounds the top part strictly below N+Q(H+1). For N < -D,
        # this beats every lower power and every target coefficient.
        # An error of order 3H+1 can be corrected on the ball 2H+1
        # by the derivative right inverse, losing at most H per use.
        D = 2 * (Q + 1) * (H + 1)
        stop = 3 * H + 1
        stats.update(
            {
                "outputs": len(A),
                "variables": len(vs),
                "Q": Q,
                "H": H,
                "pole_bound": D,
                "precision": stop,
            }
        )
        # The finite map has rows (output index, degree), columns (variable, degree).
        data = {
            (i, j, l): coefficients(a, stop + (p**l) * D, p)
            for i, row in enumerate(A)
            for (j, l), a in row.items()
        }
        basis = {}
        for j in vs:
            for h in range(-D, 4 * H + 1):
                col = {}
                for (i, k, l), vals in data.items():
                    if j != k:
                        continue
                    shift = h * p**l
                    for degree, x in vals.items():
                        if degree + shift < stop:
                            key = i, degree + shift
                            col[key] = (col.get(key, 0) + x) % p
                reduce_vector({k: x for k, x in col.items() if x}, basis, p, True)
        stats["rank"] = len(basis)
        target = {
            (i, j): a for i, x in enumerate(b) for j, a in coefficients(x, stop, p).items()
        }
        return reduce_vector(target, basis, p, False)


def additive_checks():
    cases = splits = shears = 0

    def check(eqs, truth):
        nonlocal cases, splits, shears
        assert S.solve(eqs) is truth, (p, eqs, truth, S.stats)
        cases += 1
        splits += S.stats["splits"]
        shears += S.stats["shears"]

    for p in (2, 3, 5):
        S = Additive(p)
        t, F = S.t, S.F
        U = (1 + t) / (1 + t + t**3)
        for h in [U, t**-3 + U, t**p + 2 * t**-1, (t - 1) ** -2]:
            for q in [p, p * p]:
                vals = S.sections(h, q)
                assert not (sum((t**i * v**q for i, v in enumerate(vals)), F.zero) - h)
        check([], True)
        check([({}, 1)], False)
        check([({}, 0)], True)
        wp = {(0, 1): 1, (0, 0): -1}
        for h, ok in [
            (0, True),
            (t, True),
            (1, False),
            (t**-1, False),
            (U, False),
            (U - 1, True),
            (t**-p - t**-1, True),
            (t**-p - t**-1 + 1, False),
        ]:
            check([(wp, h)], ok)
        # Split twice, including an incompatible component after the first split.
        check([({(0, 2): U}, U * t ** (-p * p))], True)
        check([({(0, 2): U}, U * t ** (-p))], False)
        # This shear recovers a free linear direction.
        check([({(0, 1): 1, (1, 2): t**p, (1, 0): t}, t**-2)], True)
        # A hidden Artin-Schreier obstruction survives an additive change of variables.
        # With wp(W)=W^p-W, the equation wp(X)+wp(c Y^p)=h reduces
        # to wp(X+c Y^p)=h for every c. Arbitrarily large poles can
        # cancel between the two columns only for c nonzero. Here c=U.
        hidden = {(0, 1): 1, (0, 0): -1, (1, 2): U**p, (1, 1): -U}
        for rhs, ok in [(t**-1, False), (t, True)]:
            check([(hidden, rhs)], ok)
            assert S.stats["shears"] >= 1
        # Two constraints with common X. Subtracting the first leaves a pure p-power.
        for h, ispow in [
            (t**-1, False),
            (t, False),
            (1 + U**p, True),
            (t ** (-p), True),
            (t**p + 1, True),
        ]:
            check(
                [({(0, 0): 1, (1, 1): t}, U), ({(0, 0): 1, (1, 1): t, (2, 1): 1}, U + h)],
                ispow,
            )
        # Exact criterion for w^p - w: constant and each negative p-orbit sum vanish.
        for i in range(1, 6):
            y = (t ** (-i) - t ** (-p)) / (1 + t)
            orbits = defaultdict(int)
            # Expand 1/(1+t) independently through degree zero.
            polar = defaultdict(int)
            for shift, sign in ((i, 1), (p, -1)):
                for j in range(shift + 1):
                    polar[j - shift] = (polar[j - shift] + sign * (-1) ** j) % p
            assert coefficients(y, 1, p) == {k: v for k, v in polar.items() if v}
            for k, a in polar.items():
                while k and k % p == 0:
                    k //= p
                orbits[k] += a
            check([(wp, y)], all(a % p == 0 for a in orbits.values()))
        # The obstruction is the constant term of t^(-a)/(1-t^b).
        for a, b in [(1, 1), (p, p + 1), (p + 1, p + 1), (2, 1)]:
            B = t**b
            row = {(0, 0): 1, (1, 0): 1 - B, (1, 1): B - 1}
            for i in range(1, p):
                row[1 + i, 1] = (B - 1) * B**i
            check([({(0, 0): t**a}, 1), (row, 0)], a % b != 0)
        # Invertible mixing with denominators, and a redundant row.
        r0 = {(0, 0): t, (1, 0): U}
        r1 = {(0, 0): 1, (1, 0): t}
        r2 = {k: r0[k] + t * r1[k] for k in r0}
        for err in [0, t**8]:
            check([(r0, t), (r1, U), (r2, t + t * U + err)], not err)
        # Forced witnesses for systems with mixed signs, poles and rational scalars.
        for i in range(1, 4):
            X, Y = U + t**-i, t - 1
            r = {(0, 0): 1, (0, 1): t, (1, 0): U, (1, 1): t**-1}
            rhs = X + t * X**p + U * Y + t**-1 * Y**p
            for err in [0, t**i]:
                check([(r, rhs + err), ({(0, 0): 1}, X), ({(1, 0): 1}, Y)], not err)
    assert (cases, splits, shears) == (114, 59, 30)
    print(
        "Additive systems:",
        cases,
        "cases,",
        splits,
        "row splits,",
        shears,
        "column reductions",
    )


# Independent finite-window comparisons. For a=t^m, compute the kernel
# of A(a)x+B(a)x^[p] modulo t^(mL). Each row key is the input index,
# Frobenius height (0 or 1), and exponent of a, in that order.
#
# Group the coefficients according to their exponents modulo m. The
# edge map is multiplication by p on Z/mZ in the forward direction.
# If p does not divide m it is a permutation (one predecessor in total).
# If p divides m, each vertex with predecessors has one for each digit.
# Write m=p^e n with p not dividing n. The stabilized rule uses e >=
# depth, with a positive correction depth requiring e >= depth >= 1.
# At graph level i the correction argument allows every error index
# 0 <= j <= min(i, depth). This includes a drop in j on a self-loop.
def add(x, y, p, factor=1):
    return tuple((u + factor * v) % p for u, v in zip(x, y))


def echelon(vectors, p):
    """Canonical reduced row basis."""
    piv = {}
    for v in vectors:
        for j, u in piv.items():
            if v[j]:
                v = add(v, u, p, -v[j])
        j = next((i for i, c in enumerate(v) if c), None)
        if j is None:
            continue
        c = pow(v[j], -1, p)
        v = tuple(a * c % p for a in v)
        for k, u in piv.items():
            if u[j]:
                piv[k] = add(u, v, p, -u[j])
        piv[j] = v
    return tuple(piv[i] for i in sorted(piv))


def unit(n, i):
    return (0,) * i + (1,) + (0,) * (n - 1 - i)


def full(n):
    return tuple(unit(n, i) for i in range(n))


def apply(M, v, p):
    w = (0,) * len(M[0])
    for c, u in zip(v, M):
        if c:
            w = add(w, u, p, c)
    return w


def inverse(M, target, p):
    """Column matrix M, inverse image of a subspace via elimination."""
    n = len(M)
    b = echelon([v + unit(n, i) for i, v in enumerate(M)] + [v + (0,) * n for v in target], p)
    return tuple(v[-n:] for v in b if not any(v[:-n]))


def expand(p, L, inputs, rows, m=1):
    """A x + D[d] x' = 0 for a digit edge from x' to x, a=b**m."""
    size = m * L

    def cols(power, digit):
        A = []
        for i in range(inputs):
            for j in range(size):
                v = [0] * (size * len(rows))
                for r, row in enumerate(rows):
                    for (k, f, h), c in row.items():
                        assert f in (0, 1) and h >= 0 and 0 <= k < inputs
                        pos = m * h + digit + j * (p**f)
                        if k == i and f == power and pos < size:
                            v[r * size + pos] = (v[r * size + pos] + c) % p
                A.append(tuple(v))
        return tuple(A)

    return cols(0, 0), tuple(cols(1, d) for d in range(p))


def pregraph(A, D, p, J):
    """All subspaces reached by reading finite words from the right."""
    states = [full(len(A))]
    ids = {states[0]: 0}
    transitions = []
    images = []
    for V in states:
        image = echelon(J + tuple(apply(A, x, p) for x in V), p)
        images.append(len(image) - len(J))
        row = []
        for d in range(p):
            W = inverse(D[d], image, p)
            if W not in ids:
                ids[W] = len(states)
                states.append(W)
            row.append(ids[W])
        transitions.append(tuple(row))
    sizes = tuple(len(V) for V in states)
    return transitions, sizes, tuple(s - r for s, r in zip(sizes, images))


def thresholds(graph, p, values):
    """Minimum real base-p word for each attained dimension threshold."""
    top = 0
    while graph[top][-1] != top:
        top = graph[top][-1]
    result = []
    for k in range(1, values[top] + 1):
        action = tuple(range(len(graph)))
        seen = {}
        num = 0
        den = 1
        while action not in seen:
            seen[action] = (num, den)
            d = next(i for i, v in enumerate(graph[top]) if values[action[v]] >= k)
            num, den = p * num + d, p * den
            action = tuple(action[v[d]] for v in graph)
        num0, den0 = seen[action]
        result.append(Fraction(num - num0, den - den0))
    return result


def loop_dim(A, D, p, J, digits):
    """Cyclic nullity, modulo row space J at every vertex."""
    n, out = len(digits), len(A[0])
    cols = []
    for i, d in enumerate(digits):
        j = (i + 1) % n
        for u, v in zip(A, D[d]):
            w = [0] * (n * out)
            w[i * out : (i + 1) * out] = u
            w[j * out : (j + 1) * out] = add(w[j * out : (j + 1) * out], v, p)
            cols.append(tuple(w))
        for z in J:
            cols.append((0,) * (i * out) + z + (0,) * ((n - 1 - i) * out))
    return n * (len(A) + len(J)) - len(echelon(cols, p))


def orbit(x, p):
    assert gcd(x.denominator, p) == 1 and 0 <= x < 1
    points, digits = [], []
    y = x
    while True:
        points.append(y)
        d = int(y * p)
        digits.append(d)
        y = y * p - d
        if x == y:
            return points, digits


def cycle_rule(A, D, p, J=()):
    graph, sizes, branches = pregraph(A, D, p, J)
    cuts = thresholds(graph, p, sizes)
    weights = thresholds(graph, p, branches)
    marked = set()
    changes = {}
    for x in cuts:
        if x in marked or x == 1 or x.denominator % p == 0:
            continue
        points, digits = orbit(x, p)
        marked.update(points)
        predicted = sum(q <= y for q in weights for y in points)
        diff = loop_dim(A, D, p, J, digits) - predicted
        assert diff >= 0
        b = x.denominator
        changes[b] = changes.get(b, 0) + diff
    return tuple(weights), {b: c for b, c in changes.items() if c}


def count_grid(n, rule):
    weights, changes = rule
    total = sum(n - (n * q.numerator + q.denominator - 1) // q.denominator for q in weights)
    return total + sum(c for b, c in changes.items() if n % b == 0)


class Window:
    """Precompute a dimension rule from the maps on exponent blocks."""

    def __init__(self, p, L, inputs, rows):
        if p < 2 or L < 1 or inputs < 1 or not rows:
            raise ValueError("Need a prime, a positive length, inputs and rows.")
        A, D = expand(p, L, inputs, rows)
        J = ()
        # k=0 leaves have no predecessor contributions.
        layers = []
        while True:
            H = inverse(A, J, p)
            increment = len(H) - len(J)
            new = echelon([apply(M, x, p) for M in D for x in H], p)
            if new == J:
                break
            assert len(new) > len(J)
            layers.append(increment)
            J = new
        self.depth = h = len(layers)
        self.p = p
        # Below saturation use the prime-to-p part of m as the base step.
        self.small = []
        for e in range(h):
            AA, DD = expand(p, L, inputs, rows, p**e)
            self.small.append(cycle_rule(AA, DD, p))
        weights, self.corrections = cycle_rule(A, D, p, J)
        assert weights == (Fraction(0),) * len(H)
        self.slope = sum(
            Fraction((p - 1) * v, p ** (k + 1)) for k, v in enumerate(layers)
        ) + Fraction(increment, p**h)

    def dimension(self, m):
        if m < 1:
            raise ValueError("m must be positive")
        n = m
        for rule in self.small:
            if n % self.p:
                return count_grid(n, rule)
            n //= self.p
        value = m * self.slope
        assert value.denominator == 1
        return int(value) + sum(c for b, c in self.corrections.items() if m % b == 0)


def direct(p, L, inputs, rows, m, unit=None):
    """Build each column in the original t coordinate. No fractional graph."""
    N = m * L
    powers = [{0: 1}]
    u = unit if unit is not None else {0: 1}
    for h in range(1, L):
        curr = {}
        for i, x in powers[-1].items():
            for j, y in u.items():
                pos = i + m + j
                if pos < N:
                    curr[pos] = (curr.get(pos, 0) + x * y) % p
        powers.append(curr)
    piv = {}
    for i in range(inputs):
        for j in range(N):
            col = {}
            for r, row in enumerate(rows):
                for (k, f, h), c in row.items():
                    if k != i or h >= L or c % p == 0:
                        continue
                    for shift, b in powers[h].items():
                        pos = shift + j * p**f
                        if pos < N:
                            q = r * N + pos
                            col[q] = (col.get(q, 0) + c * b) % p
            while col:
                q = max(col)
                x = col[q]
                if not x:
                    del col[q]
                elif q not in piv:
                    s = pow(x, -1, p)
                    piv[q] = {v: b * s % p for v, b in col.items() if b}
                    break
                else:
                    for v, b in piv[q].items():
                        col[v] = (col.get(v, 0) - x * b) % p
    return inputs * N - len(piv)


def cases():
    for p, L in [(2, 3), (3, 2), (5, 2)]:
        for coeff in product(range(p), repeat=2 * L):
            yield p, L, 1, [{(0, f, h): coeff[f * L + h] for f in range(2) for h in range(L)}]
    # All pairs of 2 x 2 matrices at L=1, including rank defects.
    for c in product(range(2), repeat=8):
        yield (
            2,
            1,
            2,
            [
                {(j, f, 0): c[4 * i + 2 * j + f] for j in range(2) for f in range(2)}
                for i in range(2)
            ],
        )
    for p, L in [(2, 2), (3, 2)]:
        for c in product(range(p), repeat=4):
            yield (
                p,
                L,
                2,
                [
                    {(0, 0, 1): c[0], (0, 1, 0): 1, (1, 0, 0): c[1], (1, 1, 1): 1},
                    {(0, 0, 0): c[2], (1, 1, 0): c[3], (1, 0, 1): 1},
                ],
            )
    for p in (2, 3, 5):
        # Longer Frobenius chains, several branches and a nontrivial return.
        yield p, 3, 2, [{(0, 1, 0): 1, (1, 0, 0): -1}, {(1, 1, 0): 1, (0, 0, 1): -1}]
        yield (
            p,
            2,
            3,
            [
                {(0, 1, 0): 1, (1, 0, 0): -1},
                {(1, 1, 0): 1, (2, 0, 0): -1},
                {(2, 1, 0): 1, (0, 0, 1): -1},
            ],
        )
        yield p, 2, 2, [{(0, 1, 0): 1, (1, 0, 0): -1}, {(1, 1, 0): 1}]
        yield (
            p,
            3,
            3,
            [{(0, 1, 0): 1, (1, 0, 0): -1}, {(1, 1, 0): 1, (2, 0, 0): -1}, {(2, 1, 0): 1}],
        )
        yield (
            p,
            4,
            3,
            [
                {(0, 1, 0): 1, (1, 0, 0): -1},
                {(1, 1, 0): 1, (2, 0, 1): 1},
                {(2, 1, 0): 1, (2, 0, 1): -1},
            ],
        )


def check_windows():
    total = checks = wild = depth = high = corrections = 0
    for p, L, r, rows in cases():
        w = Window(p, L, r, rows)
        total += 1
        depth = max(depth, w.depth)
        corrections += bool(w.corrections)
        for m in sorted({*range(1, 17), p * p, p**3, p**2 - 1, p**3 - 1, 2 * p * p + 1}):
            k = w.dimension(m)
            assert k == direct(p, L, r, rows, m), (p, L, r, rows, m, k, vars(w))
            checks += 1
            wild += m % p == 0
            high += w.depth >= 2 and m % (p**w.depth) == 0
    assert (total, checks, wild, high, depth, corrections) == (1138, 21859, 6880, 120, 3, 322)
    print(
        "Window formulas:",
        total,
        "systems,",
        checks,
        "direct matrices,",
        wild,
        "with p|m,",
        high,
        "saturated at depth >=2, max depth",
        depth,
        "and",
        corrections,
        "systems with return corrections",
    )


def check_cuts():
    counter = 0
    for p in (2, 3, 5, 7):
        # At length 3m, x^p=a*x has m unconstrained terminal digits
        # and one extra dimension exactly when (p-1) divides m.
        eq = [{(0, 1, 0): 1, (0, 0, 1): -1}]
        w = Window(p, 3, 1, eq)
        assert w.slope == 1 and w.corrections == {p - 1: 1}
        for m in range(1, 41):
            assert direct(p, 3, 1, eq, m) == m + int(m % (p - 1) == 0) == w.dimension(m)
            counter += 1
        # x^{p^2}=a*x, with a two-step digit orbit at 1/(p^2-1).
        coupled = [{(0, 1, 0): 1, (1, 0, 0): -1}, {(1, 1, 0): 1, (0, 0, 1): -1}]
        u = Window(p, 3, 2, coupled)
        assert u.slope == 1 and u.corrections == {p * p - 1: 1}
        for m in range(1, 2 * p * p + 1):
            assert (
                direct(p, 3, 2, coupled, m) == m + int(m % (p * p - 1) == 0) == u.dimension(m)
            )
            counter += 1
    assert counter == 334
    print("Return checks:", counter, "one- and two-step cases")


def perturbations():
    """Kernel of x^p + a*y^p. The image contains the p-th powers.
    Compare a=t^m to a=t^m(1+t) for the same m."""
    tame = wild = 0
    row = [{(0, 1, 0): 1, (1, 1, 1): 1}]
    for p in [2, 3, 5, 7]:
        w = Window(p, 3, 2, row)
        for m in range(1, 4 * p + 1):
            k = direct(p, 3, 2, row, m)
            j = direct(p, 3, 2, row, m, {0: 1, 1: 1})
            assert k == w.dimension(m)
            if gcd(m, p) == 1:
                assert k == j
                tame += 1
            else:
                assert k - j == 2 * m // p
                wild += 1
    assert (tame, wild) == (52, 16)
    print("Unit comparisons:", tame, "tame matches,", wild, "wild changes")


if __name__ == "__main__":
    frobenius_checks()
    matrix_checks()
    lifts()
    odd_lifts()
    mixed_lifts()
    semilinear()
    contractions()
    common_witness()
    additive_checks()
    check_cuts()
    perturbations()
    check_windows()
    print("PASS (finite checks only)")
