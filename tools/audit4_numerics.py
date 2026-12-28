#!/usr/bin/env python3
"""Audit 4: independent 50/80-digit reproduction of the manuscript's printed numbers.

Run: python3 tools/audit4_numerics.py
Written independently of tools/audit3_numerics.py. It parses Table 3 from
Draft.md and asserts every printed anchor that Audit 4 checked, including the
numbers added in Audit 4 round 2 (2025 re-selection, fermion-branch N=33
family, x=5 recoil edge, endpoint offsets, Super-Kamiokande ratio range).
This is numerical reproduction; Lean supplies the interval certificates.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import mpmath as mp

ROOT = Path(__file__).resolve().parent.parent
TEXT = (ROOT / "Draft.md").read_text()
OUT = ROOT / "research/audit4/numerics.json"
checks = []


def ok(name, cond):
    assert cond, name
    checks.append(name)


def near(name, x, center, tol):
    ok(f"{name}: {mp.nstr(x, 15)} ~ {center} ± {tol}", abs(x - mp.mpf(center)) <= mp.mpf(tol))


def compute(dps):
    mp.mp.dps = dps
    checks.clear()
    a = 1 / mp.mpf("137.035999084"); pi = mp.pi; cos2 = mp.cos(pi / 10) ** 2
    c = mp.mpf(299792458); G = mp.mpf("6.67430e-11")

    def scale(hb, evkg):
        ms = mp.sqrt(hb * c / G) / (evkg * 10**6) / mp.sqrt(8 * pi)
        bare = mp.mpf(1000) / 15 * ms * a**11
        return ms, bare, bare * (1 + a * cos2 * (1 - 10 * a))

    ms, m0b, m0 = scale(mp.mpf("1.054571817e-34"), mp.mpf("1.78266192e-36"))
    m0x = scale(mp.mpf("6.62607015e-34") / (2 * pi), mp.mpf("1.602176634e-19") / c**2)[2]
    ok("M*_Pl in (2.43532,2.43533)e21", mp.mpf("2.43532e21") < ms < mp.mpf("2.43533e21"))
    ok("alpha^11 in (3.12477,3.12478)e-24", mp.mpf("3.12477e-24") < a**11 < mp.mpf("3.12478e-24"))
    near("m0 bare", m0b, "0.50732", "5e-6")
    ok("m0 in (0.510425,0.510429)", mp.mpf("0.510425") < m0 < mp.mpf("0.510429"))
    near("m0 script", m0, "0.510426608981925", "1e-15")
    near("m0 exact SI", m0x, "0.510426608672186", "1e-15")
    near("C1 enclosure script", m0, "0.510426609", "1e-8")
    near("C1 enclosure exact", m0x, "0.510426609", "1e-8")
    rel = mp.mpf("0.00015") / (2 * mp.mpf("6.67430")); sm0 = rel * m0
    near("sigma_m0/m0", rel, "1.1237e-5", "5e-10")
    near("sigma_m0", sm0, "5.74e-6", "5e-9")
    mmu = mp.mpf("105.6583745"); me = mp.mpf("0.51099895")
    ok("m_mu/m0 in (206.9999,207.0002)", mp.mpf("206.9999") < mmu / m0 < mp.mpf("207.0002"))
    near("m_mu/m0 four decimals", mmu / m0, "207.0001", "5e-5")

    xi = a * (1 - pi * a * cos2); api = a / (2 * pi)
    A = api * (1 + xi * mp.log(10) / (2 * pi) * (1 - mp.mpf(1) / 207)); B = api * xi
    F = lambda r: 207 / (1 + A - B * mp.log(r))
    R = mp.findroot(lambda r: F(r) - r, 207); de = A - B * mp.log(R)
    ok("206.76838 < R* < 206.76839", mp.mpf("206.76838") < R < mp.mpf("206.76839"))
    near("measured m_mu/m_e", mmu / me, "206.76828", "5e-6")
    ok("|1/R* - m_e/m_mu| < 3e-9", abs(1 / R - me / mmu) < mp.mpf("3e-9"))
    AF = mp.sqrt(mp.mpf(3) / 4) / (xi * R); nu = 10 * xi; C = pi / (2 * nu)
    KF = mp.mpf(3) / 2 * xi; pz = 10 * (mp.sqrt(a) + a / 2)
    ok("0.58 < A_F < 0.6", mp.mpf("0.58") < AF < mp.mpf("0.6"))
    ok("phi_Zak in (0.89073219,0.89073220)", mp.mpf("0.89073219") < pz < mp.mpf("0.89073220"))

    def dfree(n, boson=False, xi_=xi):
        if xi_ is xi:
            nu_, C_, KF_, AF_ = nu, C, KF, AF
        else:
            A2 = api * (1 + xi_ * mp.log(10) / (2 * pi) * (1 - mp.mpf(1) / 207)); B2 = api * xi_
            R2 = mp.findroot(lambda r: 207 / (1 + A2 - B2 * mp.log(r)) - r, 207)
            nu_ = 10 * xi_; C_ = pi / (2 * nu_); KF_ = mp.mpf(3) / 2 * xi_
            AF_ = mp.sqrt(mp.mpf(3) / 4) / (xi_ * R2)
        return (nu_ / pi * (n * mp.atan(C_ / n) - 207 * mp.atan(C_ / 207))
                + AF_ * (mp.sin(KF_ * n + pz) - mp.sin(KF_ * 207 + pz))
                - (3 / (8 * pi) if boson else 0))

    dpn = lambda n: -2 / pi * mp.atan(mp.mpf(10) / n) * (1 + a * (10 + pi))
    sth = api**2 * m0
    table = {"electron": (1, None), "muon": (207, False), "tau": (3481, False), "up": (5, None),
             "down": (9, False), "strange": (183, False), "charm": (1247, "pair"),
             "bottom": (8195, False), "top": (338091, False), "$W$": (157455, True),
             "$Z$": (178651, True), "Higgs": (245109, True)}
    rows = []
    for name, (n, kind) in table.items():
        line = next(t for t in TEXT.splitlines() if t.startswith(f"| {name} |") and len(t.split("|")) == 10)
        cells = [x.strip() for x in line.split("|")[1:-1]]
        meas, sig = cells[6].strip("$").replace("\\times10^{-10}", "e-10").replace("\\times10^{-6}", "e-6").split("\\pm")
        meas = mp.mpf(meas); sig = mp.mpf(sig)
        if kind == "pair":
            d = mp.mpf(0); mass = 2 * n * m0; ntot = 2 * n
        else:
            d = de if n == 1 else (dpn(n) if n == 5 else dfree(n, kind)); mass = m0 * abs(n + d); ntot = n
        D = sig**2 + (sth**2 if n == 1 else 0); v = sm0 * ntot
        z = (mass - meas) / mp.sqrt(D + v * v)
        pd, pm, pzv = (mp.mpf(cells[4].strip("$")), mp.mpf(cells[5].strip("$")), mp.mpf(cells[7].strip("$")))
        near(f"T3 {name} delta", d, pd, "5e-7"); near(f"T3 {name} mass", mass, pm, "5e-5")
        near(f"T3 {name} z", z, pzv, "5e-4")
        rows.append(dict(name=name, n=n, ntot=ntot, kind=kind, mass=mass, r=mass - meas, D=D, v=v, z=z, pz=pzv))
    diag = sum(x["z"] ** 2 for x in rows)
    near("diagonal chi2", diag, "0.01747412", "5e-9")
    near("rounded pulls sum", sum(x["pz"] ** 2 for x in rows), "0.017374", "1e-12")
    ok("all |z| < 0.10", max(abs(x["z"]) for x in rows) < mp.mpf("0.10"))

    def cov(resp):
        u = [x["r"] / mp.sqrt(x["D"]) for x in rows]; p = [q / mp.sqrt(x["D"]) for q, x in zip(resp, rows)]
        return sum(t * t for t in u) - sum(s * t for s, t in zip(u, p)) ** 2 / (1 + sum(t * t for t in p))
    cl = cov([x["v"] for x in rows]); cx = cov([rel * x["mass"] for x in rows])
    ok("0.11 <= chi2_cov <= 0.16", mp.mpf("0.11") <= cl <= mp.mpf("0.16"))
    ok("Mahalanobis radius <= 0.40", mp.sqrt(cl) <= mp.mpf("0.40"))

    n12 = mp.mpf(12)
    for k, aic, lo, hi in [(0, "-23.982526", "2.959e6", "2.986e6"), (1, "-21.982526", "8.54e5", "8.62e5"), (8, "-7.982526", "142", "144")]:
        near(f"T5 k={k} dAIC", diag + 2 * k - 24, aic, "5e-7")
        bf = n12 ** (mp.mpf(12 - k) / 2) * mp.exp(-diag / 2)
        ok(f"T5 k={k} proxy in [{lo},{hi}]", mp.mpf(lo) <= bf <= mp.mpf(hi))
        near(f"T5 k={k} dBIC", diag - (12 - k) * mp.log(12), {0: "-29.80", 1: "-27.32", 8: "-9.92"}[k], "5e-3")

    d2 = 2 * m0
    bfs = []
    for x, lo, hi in zip(rows[:5], ["7.01e4", "342.4", "4.417", "5.815", "5.811"], ["7.06e4", "343.1", "4.419", "5.819", "5.819"]):
        se = mp.sqrt(x["D"] + x["v"] ** 2); bf = d2 / (mp.sqrt(2 * pi) * se) * mp.exp(-x["z"] ** 2 / 2); bfs.append(bf)
        ok(f"null BF {x['name']} in [{lo},{hi}]", mp.mpf(lo) <= bf <= mp.mpf(hi))
    prod = bfs[0] * bfs[1] * bfs[2] * bfs[3] * bfs[4]
    ok("null product in [3.58,3.63]e9", mp.mpf("3.58e9") <= prod <= mp.mpf("3.63e9"))
    ok("|Theta-1| <= 0.016 at s=1/2", 2 * mp.exp(-2 * pi**2 / 4) + 2 * mp.exp(-8 * pi**2 / 4) <= mp.mpf("0.016"))

    # 2025 fixed assignment and ML re-selection (A4-5).
    upd = {"muon": ("105.6583755", "2.3e-6", "-0.057"), "top": ("172560", "310", "+0.034"), "Higgs": ("125200", "110", "-0.815")}
    z25 = {}
    for x in rows:
        if x["name"] in upd:
            mval, s, zc = upd[x["name"]]
            z25[x["name"]] = (x["mass"] - mp.mpf(mval)) / mp.sqrt(mp.mpf(s) ** 2 + x["v"] ** 2)
            near(f"2025 {x['name']} z", z25[x["name"]], zc, "5e-4")
        else:
            z25[x["name"]] = x["z"]
    chi25 = sum(t * t for t in z25.values())
    ok("2025 chi2 in [0.67,0.70]", mp.mpf("0.67") <= chi25 <= mp.mpf("0.70"))
    ok("2025 all |z|<1", max(abs(t) for t in z25.values()) < 1)
    bf25 = n12**6 * mp.exp(-chi25 / 2)
    ok("2025 proxy in [1.9,2.3]e6", mp.mpf("1.9e6") <= bf25 <= mp.mpf("2.3e6"))
    for nm, mval, s, bos, n0, nexp, mexp, zexp in [("H", 125200, 110, True, 245109, 245285, "125199.7523", "-0.0023"),
                                                   ("t", 172560, 310, False, 338091, 338071, "172560.2312", "0.0007")]:
        best = min(((abs(m0 * abs(n + dfree(n, bos)) - mval), n) for n in range(n0 - 400, n0 + 401, 2)))
        n = best[1]; mm = m0 * abs(n + dfree(n, bos)); zz = (mm - mval) / mp.sqrt(mp.mpf(s) ** 2 + (sm0 * n) ** 2)
        ok(f"2025 ML re-selection {nm} N={nexp}", n == nexp)
        near(f"2025 ML {nm} mass", mm, mexp, "5e-5"); near(f"2025 ML {nm} z", zz, zexp, "5e-5")

    # PN branch and back-reaction.
    aa = 2 / pi * (1 + a * (10 + pi)); q1 = 5 - aa * mp.atan(2)
    qs = mp.findroot(lambda q: q - (5 - aa * mp.atan(10 / q)), 4.2)
    near("q1", q1, "4.2275745944", "1e-10"); near("q*", qs, "4.1803483616", "1e-10")
    near("m0|q1-q*|", m0 * (q1 - qs), "0.02411", "5e-6")
    ok("back-reaction bound < 1/8", (aa / 10) / (1 - aa / 10) * (5 - q1) < mp.mpf(1) / 8)
    ok("up mass in (2.157,2.158)", mp.mpf("2.157") < m0 * q1 < mp.mpf("2.158"))

    # Circulant order (dependency of 207 then 3481).
    lam = sorted(1 + mp.sqrt(2) * mp.cos(mp.mpf(2) / 9 + 2 * pi * k / 3) for k in range(3))
    raw = (lam[1] / lam[0]) ** 2
    ok("206.77 < raw ratio < 206.771", mp.mpf("206.77") < raw < mp.mpf("206.771"))
    for r_ in (200, 210, R):
        d_ = A - B * mp.log(r_)
        ok(f"corrected mu in (206.99,207.02) at R={mp.nstr(r_, 8)}", mp.mpf("206.99") < raw * (1 + d_) < mp.mpf("207.02"))
        t_ = (lam[2] / lam[0]) ** 2 * (1 + d_)
        ok(f"corrected tau in (3481.2,3481.7) at R={mp.nstr(r_, 8)}", mp.mpf("3481.2") < t_ < mp.mpf("3481.7"))
    ok("tau minus slip in (3481.0,3481.4)", mp.mpf("3481.0") < (lam[2] / lam[0]) ** 2 * (1 + de) - dfree(3481) < mp.mpf("3481.4"))
    u, v = 1, mp.sqrt(207); x = 2 * (u + v) + mp.sqrt(3 * (u * u + v * v) + 12 * u * v)
    ok("Koide x^2 in (3480.995,3480.998)", mp.mpf("3480.995") < x * x < mp.mpf("3480.998"))
    Q = lambda m: sum(m) / sum(mp.sqrt(t) for t in m) ** 2
    ok("|Q(1,207,3481)-2/3| < 2e-7", abs(Q([1, 207, 3481]) - mp.mpf(2) / 3) < mp.mpf("2e-7"))
    ok("model |Q-2/3| <= 4e-6", abs(Q([m0 * (1 + de), 207 * m0, m0 * (3481 + dfree(3481))]) - mp.mpf(2) / 3) <= mp.mpf("4e-6"))

    # Neutrinos.
    s_ = api**2 * m0 / (33 * (1 + de))
    ok("s in [2.0836,2.0845]e-8 MeV", mp.mpf("2.0836e-8") <= s_ <= mp.mpf("2.0845e-8"))
    m2 = s_ * (mp.sqrt(2) - 1) * 10**6; m3 = s_ * (mp.sqrt(2) + 1) * 10**6
    near("nu2", m2, "0.00863", "5e-6"); near("nu3", m3, "0.05031", "5e-6")
    near("dm21", m2 * m2, "7.45e-5", "5e-8"); near("dm31", m3 * m3, "2.531e-3", "5e-7")
    near("sum m_nu", m2 + m3, "0.0589", "5e-5")
    ok("(c/M-)^2 < 8e-9", (a * (1 + mp.sqrt(2)) / (2 * pi * 33 * (1 + de))) ** 2 < mp.mpf("8e-9"))
    ratio = 17 - 12 * mp.sqrt(2)
    near("non-SK low", mp.mpf("7.30") / mp.mpf("2.559") / 100, "0.028527", "5e-7")
    near("non-SK high", mp.mpf("7.68") / mp.mpf("2.511") / 100, "0.030585", "5e-7")
    near("SK low", mp.mpf("7.30") / mp.mpf("2.534") / 100, "0.028808", "5e-7")
    near("SK high", mp.mpf("7.68") / mp.mpf("2.494") / 100, "0.030794", "5e-7")
    ok("ratio inside both ranges", mp.mpf("0.028808") < ratio < mp.mpf("0.030585"))
    for zval, zc in [((m2 * m2 - mp.mpf("7.49e-5")) / mp.mpf("0.19e-5"), "-0.2"), ((m3 * m3 - mp.mpf("2.534e-3")) / mp.mpf("0.023e-3"), "-0.1"),
                     ((m3 * m3 - mp.mpf("2.513e-3")) / mp.mpf("0.021e-3"), "0.9")]:
        near("neutrino pull", zval, zc, "0.05")

    # Section 6.6 endpoint offsets (A4-13).
    xi1 = a * (1 - pi * a); xi0 = a
    near("strange w=1", dfree(183, False, xi1), "0.147799", "5e-7")
    near("bottom w=0", dfree(8195, False, xi0), "0.291949", "5e-7")
    near("W w=0", dfree(157455, True, xi0), "0.080615", "5e-7")
    near("strange w=0", dfree(183, False, xi0), "0.148835", "5e-7")
    near("bottom w=1", dfree(8195, False, xi1), "0.298329", "5e-7")
    near("W w=1", dfree(157455, True, xi1), "0.352576", "5e-7")

    # Section 10.
    for n, cval in {3: "1.55597", 7: "3.65782", 11: "5.74534", 13: "6.78467", 17: "8.85638"}.items():
        near(f"ghost {n} (fermion branch)", m0 * (n + dfree(n)), cval, "5e-6")
    near("dv(33)", nu / pi * (33 * mp.atan(C / 33) - 207 * mp.atan(C / 207)), "-0.057050971", "5e-10")
    near("df(33)", AF * (mp.sin(KF * 33 + pz) - mp.sin(KF * 207 + pz)), "0.536417718", "5e-10")
    mB = m0 * (33 + dfree(33, True)); mF = m0 * (33 + dfree(33, False))
    near("m_B(33)", mB, "17.027831951", "5e-9"); near("m_F(33)", mF, "17.088760", "5e-7")
    cfg = mB - 5 * m0 / 16
    near("m_cfg(33,3,-1)", cfg, "16.868323636", "5e-9")
    near("z combined", (cfg - mp.mpf("16.88")) / mp.mpf("0.05"), "-0.234", "5e-4")
    near("z carbon", (cfg - mp.mpf("17.03")) / mp.sqrt(mp.mpf("0.11") ** 2 + mp.mpf("0.2") ** 2), "-0.708", "5e-4")
    near("f=0 sigma", (mB - mp.mpf("16.88")) / mp.mpf("0.05"), "2.96", "5e-3")
    near("sigma_mcfg", cfg * rel, "0.000190", "5e-7")
    weights = [Fraction(r * (r + 2) % 48, 48) for r in range(11)]
    distinct = {f * w for w in weights for f in (-1, 0, 1)}
    ok("13 distinct masses per branch", len(distinct) == 13)
    for lab, base, expect in [("boson", mB, [(3, -1), (7, -1)]), ("fermion", mF, [(3, -1), (4, -1), (7, -1), (10, -1)])]:
        hits = [(r, f) for r in range(11) for f in (-1, 0, 1)
                if abs(base + f * m0 * mp.mpf(weights[r].numerator) / weights[r].denominator - mp.mpf("16.88")) < mp.mpf("0.05")]
        ok(f"{lab} branch 1-sigma set {expect}", hits == expect)
    near("fermion r=4 f=-1", mF - m0 / 2, "16.833546", "5e-7"); near("fermion r=3 f=-1", mF - 5 * m0 / 16, "16.929251", "5e-7")
    near("fermion z r=4", (mF - m0 / 2 - mp.mpf("16.88")) / mp.mpf("0.05"), "-0.929", "5e-4")
    near("fermion z r=3", (mF - 5 * m0 / 16 - mp.mpf("16.88")) / mp.mpf("0.05"), "0.985", "5e-4")

    # Recoil (A4-1).
    band = (mp.mpf("0.248") - mp.sqrt(2) * mp.mpf("0.023"), mp.mpf("0.248") + mp.sqrt(2) * mp.mpf("0.023"))
    near("band low keV", band[0] * 1000, "215.47", "5e-3"); near("band high keV", band[1] * 1000, "280.53", "5e-3")
    near("3m0/7 keV", 3 * m0 / 7 * 1000, "218.754", "5e-4"); ok("m0/2 < 255.214 keV", m0 / 2 * 1000 < mp.mpf("255.214"))
    ok("x=6 window inside band", band[0] < 3 * m0 / 7 and m0 / 2 < band[1])
    ok("x=5 edge outside band", 5 * m0 / 12 < band[0]); near("x=5 edge keV", 5 * m0 / 12 * 1000, "212.68", "5e-3")
    mxe = mp.mpf("131.293") * mp.mpf("0.93149410242")
    ok("xenon 6M >= 0.73 TeV", 6 * mxe > 730)
    ok("exact recoil correction < 1 eV", (m0 / 2) ** 2 / (2 * 70000) * 10**6 < 1)
    near("half-turn gap", m0 / 2, "0.255213304", "5e-10")

    # Section 5.3 test, ghost counts, E-appendix arithmetic.
    for q in (6, 14, 18):
        mq = m0 * abs(q // 2 - 2 / pi * mp.atan(2) * (1 + a * (q + pi)))
        ok(f"q={q} up mass more than 0.9 MeV away", abs(mq - mp.mpf("2.16")) > mp.mpf("0.9"))
    rule = [n for n in range(1, 90, 2) if n not in (1, 5, 9)]
    ok("ghost rule 42, list 41", len(rule) == 42 and len([n for n in rule if n != 15]) == 41)
    ok("Wyler y in (137.036082,137.036083)", mp.mpf("137.036082") < ((mp.mpf(8) / 9) ** 4 * 1920 * pi**11) ** mp.mpf(0.25) < mp.mpf("137.036083"))
    return dict(dps=dps, m0_script=m0, m0_exact=m0x, Rstar=R, delta_e=de, chi2_diagonal=diag,
                chi2_cov_leading=cl, chi2_cov_exact=cx, chi2_2025=chi25, checks=list(checks))


if __name__ == "__main__":
    lo = compute(50); hi = compute(80)
    for k in ("m0_script", "Rstar", "chi2_diagonal", "chi2_cov_leading"):
        assert abs(lo[k] - hi[k]) < mp.mpf("1e-40"), k
    hi["manuscript_sha256"] = hashlib.sha256((ROOT / "Draft.md").read_bytes()).hexdigest()
    hi["status"] = f"PASS: {len(hi['checks'])} assertions at 50 and 80 digits"
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(hi, default=lambda x: mp.nstr(x, 30), indent=2) + "\n")
    print(hi["status"]); print("Report:", OUT)
