"""Integer enclosure of G + covered weight <= 3.90 for every interior tile.

The subdivision adapts AlyciaBHZ's order-seven checker, shared under CC BY 4.0.
https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7897413984

Divide coordinates by grid spacing s > 1. Extend both the samples and the
grid periodically. Reflect to get angle theta in [0, pi/4], then translate
by grid vectors and rotate by multiples of pi/2 so the tile center lies
in [0, 1/2]^2. The pattern is invariant under all these operations.
Lengths in G are still measured in the original physical units.
"""

R = 2000 * 2**19
counts = [0] * 17


from fractions import Fraction
from itertools import product
from pathlib import Path

def samples():
    cell = {}
    for line in Path(__file__).with_name('eight-deep-orbits.txt').read_text().splitlines():
        a, b, w = map(int, line.split())
        assert 9 <= a <= b <= 20 and 0 < w
        orbit = {(u,v) for x,y in [(a,b),(b,a)] for u,v in product([x,40-x],[y,40-y])}
        for point in orbit:
            assert point not in cell
            cell[point] = w
    mass = sum(cell.values())
    print("points", len(cell), "mass units", mass, flush=True)
    # The horizontal length at depth 1+y/40 is at most
    # 2*(sqrt(2)-1-y/40). Its width in grid units is strictly below
    # the next integer, using 1.414214 as an upper bound for sqrt(2).
    root_upper = Fraction(1414214, 1000000)
    assert root_upper ** 2 > 2
    assert 1 + Fraction(17, 40) > root_upper
    assert 2 * (root_upper - Fraction(49, 40)) < Fraction(379, 1000)
    maxima = []
    for depth in range(9, 17):
        length = int(80 * (root_upper - 1) - 2 * depth)
        maxima.append(max(sum(w for (x, y), w in cell.items()
                              if y == depth and (x - start) % 40 <= length)
                          for start in range(40)))
    assert maxima == [1083, 704, 643, 508, 172, 161, 53, 108]
    print("boundary row maxima", maxima, "total", sum(maxima), flush=True)
    boundary_charge = Fraction(553, 1000)
    assert Fraction(sum(maxima), 10000) < boundary_charge * Fraction(621, 1000)
    root_lower = Fraction(1414213, 1000000)
    assert root_lower ** 2 < 2
    # p + q is bounded above by 3*sqrt(2)-3-1/sqrt(2).
    perimeter_bonus = (3 * root_upper - 3 - 1 / root_upper + boundary_charge)
    assert 0 < perimeter_bonus
    assert perimeter_bonus * 2 * (root_upper - 1) < Fraction(91, 100)
    assert 1440000 + 36 * mass > 560000 + 37 * 39000 + 9100
    return [(a*(R//40)+i*R,b*(R//40)+j*R,w)
            for (a,b),w in cell.items() for i,j in product((-1,0,1),repeat=2)]

def ceil_ratio(a, b):
    return -(-a // b)


def check(x, y, u, depth, points):
    # Closed box for (center_x, center_y, tan(theta/2)), scaled by R.
    counts[depth] += 1
    a = (R // 4) >> depth
    b = (21 * R // 100) >> depth
    if (R + u - b)**2 > 2*R**2:
        return

    # Lower bounds on R*cos(theta), R*sin(theta), upper bound on their sum.
    z = u + b
    c = R*(R*R - z*z) // (R*R + z*z)
    t = 2*R*R*(u - b) // (R*R + (u - b)**2)
    if (R + z)**2 <= 2*R**2:
        w = R*(R*R - z*z + 2*R*z) // (R*R + z*z) + 1
    else:
        w = R*1414214 // 1000000 + 1

    # Each parallel family meets at most two lines. If only one meets,
    # its physical distance from the center is at least (v-a)/R.
    # All contributions below are rounded upwards in units of 1/10000.
    two = ceil_ratio(20000*R, R + c + t)
    cap = ceil_ratio(10000*R, c)

    def family(v):
        if not t:
            return cap
        single = ceil_ratio(5000*(w - 2*(v - a))*R, c*t)
        return max(two, min(cap, single))

    grid = family(x) + family(y)

    # A covered sample has normalized distance < 1 from the true center.
    # In the axes at the midpoint angle parameter, either projection grows
    # by at most 2*b/R, since 2*atan has derivative <= 2. Moving the center
    # to the box midpoint costs at most sqrt(2)*a/R <= 3*a/(2*R) more.
    C, T, den = R*R - u*u, 2*u*R, R*R + u*u
    limit = den * (R//2 + ceil_ratio(3*a, 2) + 2*b)
    possible = [(p, q, m) for p, q, m in points
                if abs(C*(p-x) + T*(q-y)) <= limit
                and abs(T*(p-x) - C*(q-y)) <= limit]
    mass = sum(m for _, _, m in possible)
    if grid + mass <= 39000:
        return
    if depth == 16 or a % 2 or b % 2:
        raise ArithmeticError((x, y, u, depth, grid, mass))

    for X in (x - a//2, x + a//2):
        for Y in (y - a//2, y + a//2):
            for U in (u - b//2, u + b//2):
                check(X, Y, U, depth + 1, possible)


if __name__ == "__main__":
    # sqrt(2)-1 < 0.42, so the root covers the full parameter range.
    check(R//4, R//4, 21*R//100, 0, samples())
    print(counts, sum(counts))
