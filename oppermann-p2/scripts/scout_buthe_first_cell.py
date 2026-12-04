#!/usr/bin/env python3
"""Numerical parameter scout for the first cubic Büthe cell.

Supply the pinned Zeta project's data/lmfdb_zeta.txt. Candidate ordinates and
finite sums here are floating point. Exact sign, width and arithmetic proofs
are separate from this exploratory calculation.
"""

import argparse
from math import log, pi, sqrt

import numpy as np


CELL_LEFT = 2**22
CELL_WIDTH = 64
VERIFIED_HEIGHT = 10181.405
VERIFIED_COUNT = 10356
LIMIT = .81
PAIRS = [(500, 1000), (1000, 2000), (1000, 4000), (2000, 4000),
         (2000, 6000), (3000, 6000), (4000, 8000), (5000, 10000)]


def poisson_allowance(beta):
    return np.log(beta / (2 * pi)) / 2 + 7 / (3 * beta)


def xi_log_interval(beta):
    """Analytic model: asymptotic digamma up to 1/(12z²) plus a z^-4 remainder.

    The two-sided formula follows if the Stirling first-order digamma bounds
    are used on the positive axis. For beta >= 500 the Euler product term is
    far smaller than 1e-20. This function does not certify those estimates.
    """
    s = beta + .5
    z = s / 2
    approx = 1 / s + 1 / (s - 1) + .5 * (log(z / pi) - 1 / (2 * z) - 1 / (12 * z*z))
    err = 1 / (240*z**4) + 1e-20
    return approx - err, approx + err


def difference_remainder(gamma_upper, idx, pair):
    b1, b2 = pair
    low2, _ = xi_log_interval(b2)
    _, high1 = xi_log_interval(b1)
    total_ub = (high1 / b1 - low2 / b2) / (b2*b2 - b1*b1)
    summands = 2 / ((b1*b1 + gamma_upper**2) * (b2*b2 + gamma_upper**2))
    residual = total_ub - np.cumsum(summands)[idx]
    if np.any(residual < 0):
        raise ValueError("computed quartic remainder is negative")
    return residual


def ratio_cap(t, lam, side, pair):
    """Bound spectral decay relative to the positive quartic Poisson difference.

    Pair shifts (0,3λ±1/2) and (λ±1/2,2λ±1/2). For a squared pair the
    difference after cross multiplication is affine in t². If both slopes
    and both initial differences are nonnegative, the ratio is at most one.
    Otherwise use the elementary bound omitting the real shifts.
    """
    b1, b2 = pair
    a = .5 + side * lam
    b = .5 + side * 2*lam
    c = .5 + side * 3*lam
    first = c*c - 2*b1*b1
    second = a*a + b*b - 2*b2*b2
    cap = (1 + (b1 / t)**2) * (1 + (b2 / t)**2)
    if first >= 0 and second >= 0:
        cap = np.where((first*t*t >= b1**4)
                       & (second*t*t+a*a*b*b >= b2**4), 1., cap)
    return cap


def spectral_prefix(gamma, delta, idx, lam, side, width=64):
    x = CELL_LEFT if side == 1 else CELL_LEFT + width
    log_x = log(x)
    sqrt_x = sqrt(x)
    root = .5 + 1j * gamma
    phases = np.exp(1j * gamma * log_x)
    denominator = root.copy()
    for j in (1, 2, 3):
        denominator *= root + side*j*lam
    sample = np.cumsum(2 * sqrt_x * np.real(phases * (side * 6*lam**3) / denominator))[idx]
    radii = np.hypot(gamma-delta, .5)
    inverse_sum = 1/radii
    for j in (1, 2, 3):
        shift = np.hypot(gamma-delta, .5 + side*j*lam)
        radii *= shift
        inverse_sum += 1/shift
    locate = np.cumsum(2 * sqrt_x * 6*lam**3*delta/radii*(log_x+inverse_sum))[idx]
    rate = -sum(np.log1p(side/(j*lam)) for j in (1, 2, 3))
    main = -side*x*np.expm1(rate)
    # The lower explicit formula has an extra +2. Rounding allowance is 1e-4
    # per positive root before reflection. The secondary lower terms are
    # negligible numerically here and require a separate exact proof.
    return main + side*sample + (2 if side == 1 else 0), locate + .0002*(idx+1)


def shell_data(t, n, length=128):
    """Riemann–von Mangoldt upper counts from one-unit forward averaging.

    N(v) ≤ M(v+1) + 5 + .128 log((v+1)/(2π)) + 1/v,
    with M(u)=u/(2π)*(log(u/(2π))-1)+7/8. The zero-free exceptions in
    N=M+S+theta remainder form a countable set. At the starting endpoint
    use its candidate exact count. Values are numerical proposals here.
    """
    edges = t[:, None] * (33/32)**np.arange(length+1)
    upper_edge = edges[:, 1:] + 1
    q = upper_edge/(2*pi)
    excess = q*(np.log(q)-1)+.875 + 5 + .128*np.log(q) + 1/edges[:,1:] - n[:,None]
    return edges, excess


def shell_coefficient(edges, excess, lam, side):
    """Abel summation uses the upper count only at each right endpoint."""
    left = edges[:,:-1]
    d = np.hypot(left,.5)
    for j in (1,2,3):
        d *= np.hypot(left,.5+side*j*lam)
    w = 1/d
    total = w[:,-1]*excess[:,-1] + np.sum((w[:,:-1]-w[:,1:])*excess[:,:-1],axis=1)
    end = edges[:,-1]
    # The final tail uses the standard quartic Poisson bound at beta=end,
    # with its full allowance, so it needs no additional zero certificates.
    return 2*total + (2*poisson_allowance(end)/end**3)


def hardy_rs1(t):
    """Floating evaluation of the pinned first-order Riemann–Siegel formula."""
    import mpmath
    from scipy.special import loggamma

    t = np.array(t)
    tau = t/(2*pi)
    cutoff = np.floor(np.sqrt(tau)).astype(int)
    p = np.sqrt(tau)-cutoff
    n = np.arange(1, np.max(cutoff)+1, dtype=float)
    phase = np.imag(loggamma(.25+.5j*t)) - .5*t*log(pi)
    terms = np.cos(phase[:,None]-t[:,None]*np.log(n))/np.sqrt(n)
    approx = 2*np.sum(terms*(n <= cutoff[:,None]),axis=1)

    a = 2*pi
    u = a*(p*p-p-1/16)
    d1 = a*(2*p-1)
    d2 = 2*a
    f0, f1 = np.cos(u), -np.sin(u)*d1
    f2 = -np.cos(u)*d1**2-np.sin(u)*d2
    f3 = np.sin(u)*d1**3-3*np.cos(u)*d1*d2
    g0, g1 = np.cos(a*p), -a*np.sin(a*p)
    g2, g3 = -a*a*g0, a**3*np.sin(a*p)
    near = np.minimum(abs(p-.25),abs(p-.75)) < .02
    safe = np.where(near,1.,g0)
    psi0 = f0/safe
    psi1 = (f1-psi0*g1)/safe
    psi2 = (f2-2*psi1*g1-psi0*g2)/safe
    psi3 = (f3-3*psi2*g1-3*psi1*g2-psi0*g3)/safe

    # At the two removable singularities evaluate the regular Taylor form.
    # No division by a small cosine is needed for those rows.
    if np.any(near):
        mp = mpmath.mp.clone()
        mp.dps = 45
        for center, sg in ((.25,-1),(.75,1)):
            yy = mp.mpf(center)
            c = 2*yy-1
            reg = lambda r: sg*(c+r)*mp.sinc(2*mp.pi*r*(c+r))/mp.sinc(2*mp.pi*r)
            poly = np.array([float(v) for v in mp.taylor(reg,0,14)])
            use = abs(p-center)<.02
            psi0[use] = np.polynomial.polynomial.polyval(p[use]-center,poly)
            psi3[use] = np.polynomial.polynomial.polyval(
                p[use]-center,np.polynomial.polynomial.polyder(poly,3))
    approx -= (-1.)**cutoff*tau**(-.25)*(psi0-psi3/(96*pi*pi*np.sqrt(tau)))
    err = 6.25*tau**(-1.25)+tau**(-3.75)/32
    return approx,err


def rs_radius_profile(gamma, start):
    """Numerically screen a radius using 15% slack in the proved error bound."""
    delta = np.where(gamma <= 1000, .0002, np.where(gamma <= 10011.107, .0003, .0008))
    mask = gamma >= start
    if not np.any(mask):
        return delta, np.zeros(len(gamma),dtype=bool)
    heights = gamma[mask]
    separations = np.diff(gamma)
    cap = np.minimum(.08, .48*np.minimum(np.r_[.08,separations],np.r_[separations,.08]))[mask]

    def passes(radius):
        l, el = hardy_rs1(heights-radius)
        r, er = hardy_rs1(heights+radius)
        return (l*r < 0) & (np.minimum(abs(l)/el,abs(r)/er) >= 1.15)

    viable = passes(cap)
    lower = np.zeros(len(heights))
    upper = cap.copy()
    for _ in range(15):
        mid = (lower+upper)/2
        good = passes(mid)
        lower = np.where(good,lower,mid)
        upper = np.where(good,mid,upper)
    # A small allowance covers the outward rounding used by a decimal store.
    screened = np.minimum(upper+.000003,cap)
    success = viable & passes(screened)
    failures = mask.copy()
    failures[mask] = ~success
    delta[mask] = np.where(success,screened,delta[mask])
    return delta,failures


def scan(gamma, cutoffs, a_grid, beta, width=64, high_radius=.0008, profile=None):
    delta = (np.where(gamma <= 1000, .0002, np.where(gamma <= 10011.107, .0003, high_radius))
             if profile is None else profile)
    upper = gamma + delta
    idx = np.searchsorted(upper, cutoffs, side="right") - 1
    # Use a left-safe effective cutoff at the last included upper endpoint.
    # Give back any safe interval before the next lower endpoint.
    t = np.minimum(cutoffs, gamma[idx+1]-delta[idx+1])
    if not np.all(upper[idx] < t):
        raise ValueError("cutoff falls inside a proposed bracket")
    p_rem = np.array([poisson_allowance(b) -
                      np.cumsum(2*b/(b*b+upper*upper))[idx] for b in beta])
    potential = p_rem * (1+(beta[:,None]/t)**2) / beta[:,None]
    k = np.argmin(potential, axis=0)
    poiss = np.min(potential, axis=0)
    dp_rem = np.array([difference_remainder(upper, idx, p) for p in PAIRS])
    shell_edges, shell_excess = shell_data(t,idx+1)
    names = ("quartic", "shifted23", "shifted123", "difference", "shell")
    best_side = {key: [np.full(len(t), np.inf), np.full(len(t), np.inf)]
                 for key in names}
    per_side = {key: [[None for _ in cutoffs], [None for _ in cutoffs]] for key in names}
    amplitude = sqrt(CELL_LEFT)
    for side in (1, -1):
        si = 0 if side == 1 else 1
        x = CELL_LEFT if side == 1 else CELL_LEFT+width
        for a in a_grid:
            lam = a + .2
            signed, numerical = spectral_prefix(gamma, delta, idx, lam, side, width)
            norm_constant = 6*lam**3*sqrt(x)/amplitude
            sh2 = np.hypot(t, .5+side*2*lam)
            sh3 = np.hypot(t, .5+side*3*lam)
            ratios = np.array([ratio_cap(t, lam, side, p) for p in PAIRS])
            dp_signed = dp_rem * ratios
            which = np.argmin(dp_signed, axis=0)
            tails = dict(quartic=norm_constant*poiss/t**2,
                         shifted23=norm_constant*poiss/(sh2*sh3),
                         shifted123=norm_constant*poiss/(sh2*sh3)*t/np.hypot(t,.5+side*lam),
                         difference=norm_constant*np.min(dp_signed,axis=0),
                         shell=norm_constant*shell_coefficient(shell_edges,shell_excess,lam,side))
            subtotal = (signed + numerical + width)/amplitude
            for key, tail in tails.items():
                budget = subtotal + tail
                improvements = np.flatnonzero(budget < best_side[key][si])
                best_side[key][si][improvements] = budget[improvements]
                for i in improvements:
                    beta_param = (PAIRS[which[i]] if key=="difference" else
                                  ("33/32 shells" if key=="shell" else int(beta[k[i]])))
                    per_side[key][si][i] = (lam,beta_param,subtotal[i],tail[i])
    return t, idx+1, best_side, per_side


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zeros",required=True,help="path to pinned Zeta LMFDB ordinate list")
    parser.add_argument("--imin",type=int,default=10200)
    parser.add_argument("--imax",type=int,default=40000)
    parser.add_argument("--istep",type=int,default=100)
    parser.add_argument("--lambda-step",type=int,default=40)
    parser.add_argument("--width",type=int,default=CELL_WIDTH)
    parser.add_argument("--high-radius",type=float,default=.0008)
    parser.add_argument("--rs-profile-start",type=float,
                        help="numerically screen adaptive RS radii above this height")
    parser.add_argument("--extra-cutoff",type=float,action="append",default=[])
    args = parser.parse_args()
    candidate = list(map(float,np.arange(args.imin,args.imax+1,args.istep)))
    candidate += [VERIFIED_HEIGHT, 12000, 14000, 16000, 18000, 20000, 24000, 30000, 40000]
    cutoffs=np.array(sorted(set(candidate + args.extra_cutoff)))
    limit = max(cutoffs) + 20
    gamma = []
    with open(args.zeros) as f:
        for row in f:
            _, value = row.split()
            y = float(value)
            if y > limit:
                break
            gamma.append(y)
    beta=np.arange(10,6251,20)
    beta=np.unique(np.append(beta,[1000,2000]))
    a_grid=sorted(set(range(1500,14001,args.lambda_step)) | {2997,8149})
    gamma = np.array(gamma)
    profile = None
    if args.rs_profile_start is not None:
        profile, failures = rs_radius_profile(gamma, args.rs_profile_start)
        keep = (gamma >= args.rs_profile_start) & (gamma <= max(cutoffs))
        print("RS profile count, failures, max radius:", np.count_nonzero(keep),
              np.count_nonzero(failures & keep), np.max(profile[keep]))
        for height in [5000, 10011.107, 22003.70687, 22420.50951, 24000]:
            region = keep & (gamma <= height)
            if np.any(region):
                print("RS profile through", height, "roots",np.count_nonzero(region),
                      "radius>.0008",np.count_nonzero(region & (profile>.0008)),
                      "max",np.max(profile[region]))
    t,n,values,parameters=scan(gamma, cutoffs, a_grid, beta, args.width, args.high_radius, profile)
    for key,(lo,hi) in values.items():
        print("\n"+key)
        passing = np.flatnonzero((lo <= LIMIT) & (hi <= LIMIT))
        if len(passing):
            i=passing[0]
            print(f"first passage candidate {cutoffs[i]:.3f}, effective T={t[i]:.3f}, "
                  f"N={n[i]}, +{n[i]-VERIFIED_COUNT}")
            print("range and parameters", lo[i], hi[i], parameters[key][0][i], parameters[key][1][i])
        else:
            print("no passage on scanned grid")
        for height in sorted(set([VERIFIED_HEIGHT, 12000, 14000, 16000, 18000, 20000, 24000, 30000, 40000] + args.extra_cutoff)):
            i=np.where(cutoffs==height)[0][0]
            print(f"{height:10.3f} N={n[i]:5}  {lo[i]:.7f}  {hi[i]:.7f} "
                  f"low λ/β={parameters[key][0][i][:2]}  high λ/β={parameters[key][1][i][:2]}")

if __name__ == "__main__":
    main()
