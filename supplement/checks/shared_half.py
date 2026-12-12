"""Two-variable rational certificate for the shared probe's large-defect bound."""
from fractions import Fraction as Q
from math import comb

# Coefficients of z^i y^j after division by g^2.
POLYNOMIAL = {
    (0, 0): Q(11, 8), (2, 0): -16, (4, 0): Q(3584, 75),
    (2, 1): -32, (3, 1): 112, (4, 1): Q(-3260, 33),
    (4, 2): Q(1200, 11),
}


def least_control(z0, z1, y0, y1):
    """Map this rectangle to the unit square and use bidegree (4, 2)."""
    power = {}
    for i in range(5):
        for j in range(3):
            power[i, j] = sum(
                a * comb(k, i) * comb(l, j) * z0**(k-i) * y0**(l-j)
                * (z1-z0)**i * (y1-y0)**j
                for (k, l), a in POLYNOMIAL.items() if k >= i and l >= j
            )
    return min(
        sum(power[k, l] * Q(comb(i, k), comb(4, k))
            * Q(comb(j, l), comb(2, l)) for k in range(i+1) for l in range(j+1))
        for i in range(5) for j in range(3)
    )


if __name__ == "__main__":
    margins = [
        least_control(Q(7*i, 192), Q(7*(i+1), 192), Q(j, 12), Q(j+1, 12))
        for i in range(12) for j in range(12)
    ]
    assert min(margins) == Q(732132049, 50960793600)
    print(f"{len(margins)} rectangles, 15 coefficients each, least {min(margins)}")

