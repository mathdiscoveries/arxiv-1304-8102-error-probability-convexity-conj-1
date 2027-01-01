"""Hermetic exact and quadrature computations for Loyka-Kostina-Gagnon refutation.

Runs with Python standard library plus `ouropen_emit` only, with zero read
access to any manuscript or metadata file. Computes:
  1. Composite Simpson quadrature of the finite-m formula for the Construction 1
     Group-A error p_m(s), and the excess Delta_m = p_m(3) - (p_m(1) + p_m(5)) / 2.
  2. Numerical quadrature, in log space, of the two-dimensional formula for the
     Construction 2 auxiliary pairwise error probability PEP_aux(s) at s = 1 and
     s = 16/9 for D = m + 2 = 2^r, retaining the spherical correction delta.
  3. Floating-point evaluation of analytic Mills bounds at r = 2048.
  4. Deterministic Euclidean nearest-neighbor verification of the algebraic
     decoding equivalences in both constructions.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import math
import random

# First Party
from ouropen_emit import Emitter

SQRT2 = math.sqrt(2.0)
LOG_SQRT_2PI = 0.5 * math.log(2.0 * math.pi)


def gauss_tail(x: float) -> float:
    """Standard normal upper tail Q(x) = P(Z > x)."""
    return 0.5 * math.erfc(x / SQRT2)


def log_gauss_tail(x: float) -> float:
    """Floating-point log Q(x) by erfc or a finite continued fraction, if all values are representable."""
    if x <= 25.0:
        return math.log(0.5 * math.erfc(x / SQRT2))
    # Asymptotic continued fraction for erfcx(z) = exp(z^2) erfc(z) at z = x/sqrt(2):
    # sqrt(pi) * z * erfcx(z) = 1 / (1 + (1/2)/(z^2 + (2/2)/(1 + (3/2)/(z^2 + ...))))
    # Standard Laplace continued fraction for Mills ratio Q(x)/phi(x):
    # Q(x)/phi(x) = 1 / (x + 1 / (x + 2 / (x + 3 / (x + ...))))
    cf = 0.0
    for k in range(40, 0, -1):
        cf = k / (x + cf)
    mills_ratio = 1.0 / (x + cf)
    return -0.5 * x * x - LOG_SQRT_2PI + math.log(mills_ratio)


def mills_log_bounds(x: float) -> tuple[float, float]:
    """Analytic Mills bounds on log Q(x), x > 0, in floating point: no directed rounding, limited range."""
    common = -0.5 * x * x - LOG_SQRT_2PI
    lo = common + math.log(x / (1.0 + x * x))
    hi = common - math.log(x)
    return lo, hi


def _logsumexp(vals: list[float]) -> float:
    """Numerically stable log(sum(exp(v)))."""
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def _log1m_gauss_tail(x: float) -> float:
    """Approximate log(1 - Q(x)) = log Phi(x) with a tail cutoff: 0 when log Q(x) < -700."""
    if x < -6.0:
        return log_gauss_tail(-x)
    q = gauss_tail(x)
    if q < 1e-12:
        # Evaluate small tails through log Q(x); below the cutoff, replace the tail by 0.
        lq = log_gauss_tail(x)
        if lq < -700.0:
            return 0.0
        q_exact = math.exp(lq)
        return -q_exact - 0.5 * q_exact * q_exact
    return math.log1p(-q)


def const1_p_group_a(r: int, s: float, n_panels: int = 800) -> float:
    """Compute p_m(s) = 1 - E[Phi(Z + (sqrt(s)/2) u)^{m-1}] for m = 2^r.

    Uses composite Simpson quadrature on z in [-10, 10] with log1p stability.
    """
    m = 1 << r
    log_m = r * math.log(2.0)
    u = math.sqrt(2.0 * log_m)
    shift = 0.5 * math.sqrt(s) * u
    a, b = -10.0, 10.0
    h = (b - a) / n_panels
    total = 0.0
    for i in range(n_panels + 1):
        z = a + i * h
        w = 1.0 if (i == 0 or i == n_panels) else (4.0 if i % 2 == 1 else 2.0)
        log_phi = -0.5 * z * z - LOG_SQRT_2PI
        log_cdf_pow = (m - 1) * _log1m_gauss_tail(z + shift)
        log_term = log_phi + log_cdf_pow
        if log_term > -700.0:
            total += w * math.exp(log_term)
    correct_prob = total * (h / 3.0)
    return max(0.0, min(1.0, 1.0 - correct_prob))


def const2_log_pep_aux(
    r: int, s: float, n_y: int = 240, n_z: int = 36
) -> float:
    """Compute log PEP_aux(s) for Construction 2 at D = m + 2 = 2^r.

    Analytic integral over M = max_{1<=l<=m} Z_l below the kink, truncated Simpson for the rest of M
    and for Z_* ~ N(0, 1), with the exact formula delta = sqrt(D - 4 u^2) - sqrt(D - u^2).
    """
    m = (1 << r) - 2
    d_val = float(1 << r)
    log_m = math.log(m)
    u = math.sqrt(2.0 * log_m)
    # Rationalized exact delta = -3 u^2 / (sqrt(D - u^2) + sqrt(D - 4 u^2))
    # avoids catastrophic cancellation for large r (e.g., r = 64).
    u2 = u * u
    h_pole = math.sqrt(d_val - u2)
    h_comp = math.sqrt(d_val - 4.0 * u2)
    delta = -3.0 * u2 / (h_pole + h_comp)
    sqrt_s = math.sqrt(s)
    thresh_pair = sqrt_s * u
    const_shift = -0.5 * sqrt_s * u - 0.5 * sqrt_s * (delta * delta) / u
    delta_over_u = delta / u

    def log_f_m(y: float) -> float:
        return (
            log_m
            - 0.5 * y * y
            - LOG_SQRT_2PI
            + (m - 1) * _log1m_gauss_tail(y)
        )

    def log_integrand_y(y: float, z_star: float) -> float:
        t_comp = 2.0 * y + const_shift + delta_over_u * z_star
        thresh = thresh_pair if thresh_pair >= t_comp else t_comp
        return log_f_m(y) + log_gauss_tail(thresh)

    # Locate the peak of the y-integrand at z_* = 0 by coarse scan around u.
    y_mode = u - math.log(u * math.sqrt(2.0 * math.pi)) / u
    best_y = y_mode
    best_val = log_integrand_y(y_mode, 0.0)
    span_scan = max(4.0, 16.0 / u)
    for k in range(-200, 201):
        yc = y_mode + span_scan * (k / 200.0)
        vc = log_integrand_y(yc, 0.0)
        if vc > best_val:
            best_val = vc
            best_y = yc

    # Bracket right tail until log-integrand drops by > 45 nats.
    step = max(0.05, 0.5 / u)
    y_hi = best_y
    while log_integrand_y(y_hi, 0.0) > best_val - 45.0 and y_hi < best_y + 12.0:
        y_hi += step
    y_lo_floor = best_y
    while (
        log_integrand_y(y_lo_floor, 0.0) > best_val - 45.0
        and y_lo_floor > best_y - 12.0
    ):
        y_lo_floor -= step

    log_q_pair = log_gauss_tail(thresh_pair)
    z_lo, z_hi = -7.5, 7.5
    hz = (z_hi - z_lo) / n_z
    log_terms: list[float] = []
    for iz in range(n_z + 1):
        z_star = z_lo + iz * hz
        wz = 1.0 if (iz == 0 or iz == n_z) else (4.0 if iz % 2 == 1 else 2.0)
        log_wz = math.log(wz * hz / 3.0) - 0.5 * z_star * z_star - LOG_SQRT_2PI
        z_shift = const_shift + delta_over_u * z_star
        # Exact kink where 2 y + z_shift = thresh_pair:
        # Left piece (-inf, y_kink] integrates analytically to Phi(y_kink)^m * Q(thresh_pair).
        y_kink = 0.5 * (thresh_pair - z_shift)
        row_terms: list[float] = []
        left_log = m * _log1m_gauss_tail(y_kink) + log_q_pair
        row_terms.append(left_log)
        # Right piece [max(y_kink, y_lo_floor), y_hi] is C^infty-smooth.
        y_start = y_kink if y_kink > y_lo_floor else y_lo_floor
        if y_hi > y_start:
            hy = (y_hi - y_start) / n_y
            for iy in range(n_y + 1):
                y = y_start + iy * hy
                wy = (
                    1.0
                    if (iy == 0 or iy == n_y)
                    else (4.0 if iy % 2 == 1 else 2.0)
                )
                row_terms.append(
                    math.log(wy * hy / 3.0)
                    + log_f_m(y)
                    + log_gauss_tail(2.0 * y + z_shift)
                )
        log_terms.append(log_wz + _logsumexp(row_terms))
    return _logsumexp(log_terms)


def verify_euclidean_decoding_equivalences() -> tuple[int, int, int]:
    """Compare the algebraic events with floating-point squared distances on the sampled coordinates."""
    rng = random.Random(20261219)
    n_draws = 200
    total_checked = 0

    # Construction 1 check at r = 6 (m = 64, D = 4097) restricted to Group A.
    r1 = 6
    m1 = 1 << r1
    d1 = m1 * m1 + 1
    u1 = math.sqrt(2.0 * math.log(m1))
    h_a = math.sqrt(d1 - 0.25 * u1 * u1)
    mismatches_1 = 0
    for s in (1.0, 3.0, 5.0):
        inv_sqrt_s = 1.0 / math.sqrt(s)
        for _ in range(n_draws):
            total_checked += 1
            z = [rng.gauss(0.0, 1.0) for _ in range(m1 + 1)]
            # Received vector y = v_0 + z / sqrt(s) on coordinates 0..m1-1 and last.
            y = [z[t] * inv_sqrt_s for t in range(m1)]
            y[0] += 0.5 * u1
            y_last = h_a + z[m1] * inv_sqrt_s
            # Squared distance to Group-A point c on retained coordinates (the others add the same term for all c):
            dists = []
            for c in range(m1):
                dsq = (y_last - h_a) ** 2
                for t in range(m1):
                    val = 0.5 * u1 if t == c else 0.0
                    dsq += (y[t] - val) ** 2
                dists.append(dsq)
            err_euclid = any(dists[c] <= dists[0] for c in range(1, m1))
            err_alg = max(z[1:m1]) >= z[0] + 0.5 * math.sqrt(s) * u1
            if err_euclid != err_alg:
                mismatches_1 += 1

    # Construction 2 check at m = 64 (D = 66) for i_0 -> j_0 decoding event.
    m2 = 64
    d2 = m2 + 2
    u2 = math.sqrt(2.0 * math.log(m2))
    h2 = math.sqrt(d2 - u2 * u2)
    h2p = math.sqrt(d2 - 4.0 * u2 * u2)
    delta2 = h2p - h2
    mismatches_2 = 0
    for s in (1.0, 16.0 / 9.0):
        sqrt_s = math.sqrt(s)
        inv_sqrt_s = 1.0 / sqrt_s
        for _ in range(n_draws):
            total_checked += 1
            # Noise coordinates: z0, z*, z_1..z_m2.
            z0 = rng.gauss(0.0, 1.0)
            zstar = rng.gauss(0.0, 1.0)
            zb = [rng.gauss(0.0, 1.0) for _ in range(m2)]
            # y = i_0 + z / sqrt(s)
            y0 = -u2 + z0 * inv_sqrt_s
            ystar = h2 + zstar * inv_sqrt_s
            yb = [zb[l] * inv_sqrt_s for l in range(m2)]
            yb_norm2 = sum(v * v for v in yb)
            dist_i0 = (y0 + u2) ** 2 + (ystar - h2) ** 2 + yb_norm2
            dist_j0 = (y0 - u2) ** 2 + (ystar - h2) ** 2 + yb_norm2
            win_euclid = dist_j0 < dist_i0
            if win_euclid:
                for l in range(m2):
                    dist_bl = (
                        y0 * y0
                        + (ystar - h2p) ** 2
                        + yb_norm2
                        - yb[l] ** 2
                        + (yb[l] - 2.0 * u2) ** 2
                    )
                    if not (dist_j0 < dist_bl):
                        win_euclid = False
                        break
            m_max = max(zb)
            thresh = (
                2.0 * m_max
                - 0.5 * sqrt_s * u2
                - 0.5 * sqrt_s * (delta2 * delta2) / u2
                + (delta2 / u2) * zstar
            )
            win_alg = (z0 > sqrt_s * u2) and (z0 > thresh)
            if win_euclid != win_alg:
                mismatches_2 += 1

    return mismatches_1, mismatches_2, total_checked


def box1_mills_witness() -> bool:
    """Verbatim Box 1 Mills-ratio witness for auxiliary bounds at r = 2048."""
    from math import erfc, exp, log, pi, sqrt
    Q = lambda x: erfc(x / sqrt(2)) / 2
    C = lambda x: -x*x/2 - log(2*pi)/2
    mlo = lambda x: C(x) + log(x/(1+x*x))
    mhi = lambda x: C(x) - log(x)
    lm = (1 << 11) * log(2); u = sqrt(2 * lm)
    lo = exp(lm + mlo(0.99*u)) / 2
    hi = exp(lm + mhi(1.01*u))
    p3 = 1 - exp(-lo) - Q((0.99 - sqrt(3)/2)*u)
    p5 = hi + Q((sqrt(5)/2 - 1.01)*u)
    assert p3 > (1 + p5) / 2
    fl = mlo(1.36*u) + log(0.25)
    ce = log(3) + max(mhi(1.47*u),
           log(2) + mhi(u*u), -lo)
    assert fl > ce  # strict gap
    return True


def fmt_sci_tex(
    val: float, digits: int = 2, direction: str = 'nearest'
) -> str:
    """Format positive float in LaTeX scientific notation with explicit rounding.

    direction: 'nearest', 'up' (ceiling on mantissa), or 'down' (floor).
    """
    if val == 0.0:
        return '0'
    exp = int(math.floor(math.log10(abs(val))))
    mant = val / (10.0 ** exp)
    scale = 10.0 ** digits
    if direction == 'up':
        mant_r = math.ceil(mant * scale) / scale
    elif direction == 'down':
        mant_r = math.floor(mant * scale) / scale
    elif direction == 'nearest':
        mant_r = round(mant, digits)
    else:
        raise ValueError(f'Unknown direction: {direction!r}')
    if mant_r >= 10.0:
        mant_r /= 10.0
        exp += 1
    return f'{mant_r:.{digits}f} \\times 10^{{{exp}}}'


def round_sci_value(val: float, digits: int = 2, direction: str = 'up') -> float:
    """Return numeric value corresponding to fmt_sci_tex(val, digits, direction)."""
    exp = int(math.floor(math.log10(abs(val))))
    mant = val / (10.0 ** exp)
    scale = 10.0 ** digits
    if direction == 'up':
        mant_r = math.ceil(mant * scale) / scale
    elif direction == 'down':
        mant_r = math.floor(mant * scale) / scale
    else:
        mant_r = round(mant, digits)
    return mant_r * (10.0 ** exp)


def main() -> None:
    e = Emitter()

    # 1. Exact algebraic exponents and gap constants.
    exp1_lean = Fraction(147, 100) ** 2
    exp169_lean = Fraction(136, 100) ** 2
    exp_gap_lean = exp1_lean - exp169_lean
    e.check(
        'lean_exponent_gap_exact',
        exp1_lean == Fraction(21609, 10000)
        and exp169_lean == Fraction(18496, 10000)
        and exp_gap_lean == Fraction(3113, 10000),
    )
    e.emit('lean_exp1_sq', float(exp1_lean), fmt='.4f', note='1.47^2')
    e.emit('lean_exp169_sq', float(exp169_lean), fmt='.4f', note='1.36^2')
    e.emit('lean_exp_gap', float(exp_gap_lean), fmt='.4f', note='1.47^2-1.36^2')

    asymp_exp1 = Fraction(3, 2) ** 2
    asymp_exp169 = Fraction(4, 3) ** 2
    asymp_gap = asymp_exp1 - asymp_exp169
    e.check('asymp_gap_exact', asymp_gap == Fraction(17, 36))
    e.emit('asymp_exp1_sq', float(asymp_exp1), fmt='.2f', note='(3/2)^2')
    e.emit(
        'asymp_exp169_sq',
        float(asymp_exp169),
        fmt='.4f',
        note='(4/3)^2 = 16/9',
    )
    e.emit('asymp_exp_gap', float(asymp_gap), fmt='.4f', note='17/36')

    # 2. Construction 1 finite-m quadrature & convergence verification.
    p3_r16_coarse = const1_p_group_a(16, 3.0, n_panels=400)
    p3_r16_fine = const1_p_group_a(16, 3.0, n_panels=800)
    e.check(
        'const1_quadrature_converged',
        abs(p3_r16_fine - p3_r16_coarse) < 1e-12,
        detail=f'diff={abs(p3_r16_fine - p3_r16_coarse):.3e}',
    )

    # Scan smallest integer r >= 6 where midpoint excess Delta_{2^r} > 0.
    r_c1_min = None
    for r_scan in range(6, 30):
        p1_s = const1_p_group_a(r_scan, 1.0, n_panels=400)
        p3_s = const1_p_group_a(r_scan, 3.0, n_panels=400)
        p5_s = const1_p_group_a(r_scan, 5.0, n_panels=400)
        if p3_s > 0.5 * (p1_s + p5_s):
            r_c1_min = r_scan
            break
    assert r_c1_min is not None
    e.emit(
        'r_const1_min',
        r_c1_min,
        note='Smallest integer r >= 6 with auxiliary midpoint violation',
    )
    e.emit(
        'm_const1_min',
        1 << r_c1_min,
        note='Group-A size 2^r at first auxiliary midpoint violation',
    )

    c1_rows: list[str] = []
    c1_data: dict[int, tuple[float, float, float, float]] = {}
    for r_val in (12, 16, 32, 64, 128, 256):
        p1 = const1_p_group_a(r_val, 1.0)
        p3 = const1_p_group_a(r_val, 3.0)
        p5 = const1_p_group_a(r_val, 5.0)
        excess = p3 - 0.5 * (p1 + p5)
        c1_data[r_val] = (p1, p3, p5, excess)
        u_val = math.sqrt(2.0 * r_val * math.log(2.0))
        sign_str = '+' if excess >= 0.0 else '-'
        c1_rows.append(
            f'${r_val}$ & $2^{{{r_val}}}$ & ${u_val:.3f}$ & '
            f'${p1:.5f}$ & ${p3:.5f}$ & ${p5:.5f}$ & '
            f'${sign_str}{abs(excess):.5f}$ \\\\'
        )
    e.emit_table('tbl_const1', '\n'.join(c1_rows))
    e.check('const1_r16_positive', c1_data[16][3] > 0.0)
    e.check('const1_r256_near_half', c1_data[256][3] > 0.48)

    p1_16, p3_16, p5_16, ex_16 = c1_data[16]
    e.emit('p1_r16', p1_16, fmt='.5f', note='p_m(1) at r=16')
    e.emit('p3_r16', p3_16, fmt='.5f', note='p_m(3) at r=16')
    e.emit('p5_r16', p5_16, fmt='.5f', note='p_m(5) at r=16')
    e.emit('excess_r16', ex_16, fmt='.5f', note='Delta_m at r=16')
    within_b = (1 << 16) ** (-6)
    within_b_up = round_sci_value(within_b, 2, direction='up')
    e.check('within_b_rounded_up', within_b_up >= within_b)
    e.emit(
        'b_err_r16',
        within_b_up,
        tex=fmt_sci_tex(within_b, 2, direction='up'),
        note='Outward-rounded within-B error bound m^{-6} at r=16',
    )
    p1_256, p3_256, p5_256, ex_256 = c1_data[256]
    e.emit('p1_r256', p1_256, fmt='.5f', note='p_m(1) at r=256')
    e.emit('p3_r256', p3_256, fmt='.5f', note='p_m(3) at r=256')
    e.emit('p5_r256', p5_256, fmt='.5f', note='p_m(5) at r=256')
    e.emit('excess_r256', ex_256, fmt='.5f', note='Delta_m at r=256')

    # 3. Construction 2 numerical quadrature & mesh refinement check.
    lp1_30_c = const2_log_pep_aux(30, 1.0, n_y=240, n_z=36)
    lp1_30_f = const2_log_pep_aux(30, 1.0, n_y=480, n_z=72)
    lp169_30_c = const2_log_pep_aux(30, 16.0 / 9.0, n_y=240, n_z=36)
    lp169_30_f = const2_log_pep_aux(30, 16.0 / 9.0, n_y=480, n_z=72)
    e.check(
        'const2_quadrature_converged',
        abs(lp1_30_f - lp1_30_c) < 1e-6 and abs(lp169_30_f - lp169_30_c) < 1e-6,
        detail=(
            f'd1={abs(lp1_30_f - lp1_30_c):.2e}, '
            f'd169={abs(lp169_30_f - lp169_30_c):.2e}'
        ),
    )

    # Scan smallest integer r >= 26 with binary cardinality D = 2^r giving PEP(16/9) > PEP(1).
    r_c2_cross = None
    for r_scan in range(26, 36):
        lp1_s = const2_log_pep_aux(r_scan, 1.0, n_y=200, n_z=36)
        lp169_s = const2_log_pep_aux(r_scan, 16.0 / 9.0, n_y=200, n_z=36)
        if lp169_s > lp1_s:
            r_c2_cross = r_scan
            break
    assert r_c2_cross is not None
    e.emit(
        'r_const2_cross',
        r_c2_cross,
        note='First scanned integer r >= 26 (D = 2^r) with PEP_aux(16/9) > PEP_aux(1)',
    )

    c2_rows: list[str] = []
    c2_data: dict[int, tuple[float, float, float]] = {}
    for r_val in (20, 26, 30, 34, 40, 64):
        m_val = (1 << r_val) - 2
        log_m = math.log(m_val)
        lp1 = const2_log_pep_aux(r_val, 1.0, n_y=240, n_z=36)
        lp169 = const2_log_pep_aux(r_val, 16.0 / 9.0, n_y=240, n_z=36)
        exp1 = -lp1 / log_m
        exp169 = -lp169 / log_m
        ratio = math.exp(lp169 - lp1)
        c2_data[r_val] = (exp1, exp169, ratio)
        ratio_tex = (
            f'{ratio:.4f}' if ratio < 100.0 else fmt_sci_tex(ratio, 2)
        )
        c2_rows.append(
            f'${r_val}$ & $2^{{{r_val}}}$ & ${exp1:.4f}$ & ${exp169:.4f}$ & '
            f'${ratio_tex}$ \\\\'
        )
    e.emit_table('tbl_const2', '\n'.join(c2_rows))
    e.check('const2_r30_crossover', c2_data[30][2] > 1.0)
    e.check('const2_r64_large', c2_data[64][2] > 1e4)

    e.emit('exp1_r30', c2_data[30][0], fmt='.4f', note='-log_m PEP_aux(1) at r=30')
    e.emit('exp169_r30', c2_data[30][1], fmt='.4f', note='-log_m PEP_aux(16/9) at r=30')
    e.emit('ratio_r30', c2_data[30][2], fmt='.4f', note='PEP_aux(16/9)/PEP_aux(1) at r=30')
    e.emit('exp1_r64', c2_data[64][0], fmt='.4f', note='-log_m PEP_aux(1) at r=64')
    e.emit('exp169_r64', c2_data[64][1], fmt='.4f', note='-log_m PEP_aux(16/9) at r=64')
    e.emit(
        'ratio_r64',
        c2_data[64][2],
        tex=fmt_sci_tex(c2_data[64][2], 2),
        note='PEP_aux(16/9)/PEP_aux(1) at r=64',
    )

    # 4. Floating-point Mills-ratio diagnostics at r = 2048 (matching evidence/check.py).
    r_diag = 2048
    log_m_diag = r_diag * math.log(2.0)
    u_diag = math.sqrt(2.0 * log_m_diag)
    lo_rate = math.exp(log_m_diag + mills_log_bounds(0.99 * u_diag)[0]) / 2.0
    hi_rate = math.exp(log_m_diag + mills_log_bounds(1.01 * u_diag)[1])
    one_minus_p3_up = math.exp(-lo_rate) + gauss_tail(
        (0.99 - math.sqrt(3.0) / 2.0) * u_diag
    )
    p3_lo = 1.0 - one_minus_p3_up
    p5_hi = hi_rate + gauss_tail((math.sqrt(5.0) / 2.0 - 1.01) * u_diag)
    mid_lo = p3_lo - 0.5 * (1.0 + p5_hi)
    e.check('mills_r2048_c1_midpoint', mid_lo > 0.49999999)

    e.check(
        'mills_r2048_perturbation',
        6.0 * u_diag * u_diag * math.exp(-0.5 * log_m_diag) < 0.005,
    )
    e.check('mills_r2048_c2_tail_m', math.exp(log_m_diag + mills_log_bounds(u_diag)[1]) < 0.25)
    e.check('mills_r2048_c2_tail_zstar', 2.0 * gauss_tail(u_diag * u_diag) < 0.25)
    log_pep169_floor = mills_log_bounds(1.36 * u_diag)[0] + math.log(0.25)
    log_pep1_ceil = math.log(3.0) + max(
        mills_log_bounds(1.47 * u_diag)[1],
        math.log(2.0) + mills_log_bounds(u_diag * u_diag)[1],
        -lo_rate,
    )
    log_pep_gap = log_pep169_floor - log_pep1_ceil
    e.check('mills_r2048_c2_gap', log_pep_gap > 439.0)

    # Outward-rounded display values for analytic Mills-ratio inequalities.
    one_minus_p3_disp = round_sci_value(one_minus_p3_up, 2, 'up')
    p5_disp = round_sci_value(p5_hi, 2, 'up')
    e.check(
        'outward_sci_rounding_upper_bounds',
        one_minus_p3_disp >= one_minus_p3_up and p5_disp >= p5_hi,
        detail=f'1-p3: {one_minus_p3_disp:.3e}>={one_minus_p3_up:.3e}, p5: {p5_disp:.3e}>={p5_hi:.3e}',
    )
    e.emit('r_diag', r_diag, note='input_param: Analytic Mills-ratio diagnostic exponent r')
    e.emit('u_diag', u_diag, fmt='.2f', note='sqrt(2 ln 2^2048)')
    e.emit(
        'one_minus_p3_upper_diag',
        one_minus_p3_disp,
        tex=fmt_sci_tex(one_minus_p3_up, 2, direction='up'),
        note='Outward-rounded upper bound on 1 - p_m(3) at r = 2048',
    )
    e.emit(
        'p5_upper_diag',
        p5_disp,
        tex=fmt_sci_tex(p5_hi, 2, direction='up'),
        note='Outward-rounded upper bound on p_m(5) at r = 2048',
    )
    e.emit(
        'mid_excess_diag',
        math.floor(mid_lo * 1e8) / 1e8,
        fmt='.8f',
        note='Outward-rounded lower bound on p_m(3) - (1 + p_m(5))/2 at r = 2048',
    )
    log_pep1_up_out = math.ceil(log_pep1_ceil * 100.0) / 100.0
    log_pep169_lo_out = math.floor(log_pep169_floor * 100.0) / 100.0
    log_gap_out = math.floor(log_pep_gap * 100.0) / 100.0
    e.emit(
        'log_pep1_upper_diag',
        log_pep1_up_out,
        fmt='.2f',
        note='Outward-rounded upper bound on ln PEP_aux(1) at r = 2048',
    )
    e.emit(
        'log_pep169_lower_diag',
        log_pep169_lo_out,
        fmt='.2f',
        note='Outward-rounded lower bound on ln PEP_aux(16/9) at r = 2048',
    )
    e.emit(
        'log_pep_gap_diag',
        log_gap_out,
        fmt='.2f',
        note='Outward-rounded lower bound on ln(PEP_aux(16/9)/PEP_aux(1)) at r = 2048',
    )
    e.emit(
        'log10_pep_gap_diag',
        int(math.floor(log_pep_gap / math.log(10.0))),
        note='Base-10 orders of magnitude separating PEP_aux(16/9) and PEP_aux(1) at r = 2048',
    )

    # 5. Deterministic Euclidean nearest-neighbor equivalence verification
    #    and verbatim Box 1 Mills-ratio witness.
    e.check('box1_mills_witness', box1_mills_witness())
    mm1, mm2, n_euclid = verify_euclidean_decoding_equivalences()
    e.check(
        'euclidean_decoding_equivalences',
        mm1 == 0 and mm2 == 0,
        detail=f'mm1={mm1}, mm2={mm2}',
    )
    e.emit(
        'euclid_draws_total',
        n_euclid,
        note='Seeded Euclidean ML decoding checks across both constructions (0 mismatches)',
    )

    e.save()


if __name__ == '__main__':
    main()
