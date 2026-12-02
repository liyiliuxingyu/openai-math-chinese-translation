"""Verify the exact certification table against an integer-arithmetic reimplementation."""

import hashlib
import json
import re
from fractions import Fraction as Q
from itertools import accumulate
from math import comb
from pathlib import Path


project = Path(__file__).resolve().parents[2]
directory = project / "original/0046/build/sections"
translation = project / "translated/0046/sections/12-certificate.tex"
K = 3000
G = 100000


def round_above(rad, degree):
    """Round a radical strictly upwards, using a floor Newton iteration."""
    assert 0 <= rad < 1
    n = rad.numerator * G**degree // rad.denominator
    if n:
        y = 1 << ((n.bit_length() + degree - 1) // degree)
        while True:
            nxt = ((degree - 1) * y + n // y**(degree - 1)) // degree
            if nxt >= y:
                break
            y = nxt
    else:
        y = 0
    assert y**degree <= n < (y + 1)**degree
    return Q(y + 1, G)


def polynomials(d):
    k = d - 2
    coefficients = [comb(d, j)*comb(k, j-1)*k**(j-1) for j in range(1, d)]
    candidates = []
    for i in range(1, 500):
        num = sum(c * i**j * 50**(d-1-j) for j, c in enumerate(coefficients, 1))
        t = Q(i, 50)
        ha = sum(Q(c * (d-j), d) * t**j for j, c in enumerate(coefficients, 1))
        hb = sum(Q(c * j, d) * t**(j-1) for j, c in enumerate(coefficients, 1))
        candidates.append((i, num, Q(num, 50**(d-1)), ha, hb))
    return candidates


def ordinary_row(d, z, candidates):
    k = d - 2
    # Common positive denominators are independent of i.
    rate = K*d - k*z
    const = 50*(z+1)
    best_num, best_denominator = None, None
    best = None
    for candidate in candidates:
        i, denominator, *_ = candidate
        numerator = (const + rate*i)**d
        if best is None or numerator*best_denominator < best_num*denominator:
            best = candidate
            best_num, best_denominator = numerator, denominator

    i, _, h, ha, hb = best
    t = Q(i, 50)
    a0, a1 = Q(z, K), Q(z+1, K)
    b0, b1 = d-k*a1, d-k*a0
    lin = a1+b1*t
    w = round_above(((d+1)*lin/(d*d))**d/h, d-1)
    assert w**(d-2)*min(ha, hb) > (lin/(d-1))**(d-1)
    m = (d-1)*w
    u, v = (a1-m)/d, (b1-m)/d
    assert 0 < m < min(1, a0, b0) and min(u, v) > 0 and Q(3,20) <= v/u <= 5
    if d == 4 and z < 4000:
        assert m+2*u < Q(999,1000)
    _, gap = thresholds(d, u, v, m, d == 4 and z < 4000)
    assert gap > Q(1,1000)
    return t, w, gap


def thresholds(d, u, v, m, quartic):
    k = d-2
    def root(j, weight):
        return round_above((u*v)**j / (weight*(k*u+v)**(j-1)), j)
    bounds = [root(d, u+v)]
    if quartic:
        bounds.extend([root(3, v), max(root(2, min(3*u,2*v,u+v)), round_above(u*u/3,2))])
    else:
        bounds.extend(root(j, min(u,v)) for j in range(d-1,1,-1))
    bounds.append(max(u/2, min(u, v/((d-1)*(k-1)+(d==4)))))
    return bounds, 1 - m - sum(accumulate(bounds, max))


def derivative_checks():
    count = 0
    for k in range(2,7):
        for t in [Q(3,20),Q(5)]:
            for a,b in [(1,0),(0,1),(1,1)]:
                for h in range(2,k+3):
                    den = h*(k+t)*(a+b*t)
                    num = (1+t)*den-t*((h-1)*(k+1)*(a+b*t)+(a+b)*(k+t))
                    assert num >= 0 and num**h < (k+t)**(h-1)*(a+b*t)*den**h
                    count += 1
    return count


def quartic_extension():
    e = Q(1,10**6)
    a0, a1 = 1-e, Q(3001,3000)
    b0, b1 = 4-2*a1, 2+2*e
    i, _, h, ha, hb = polynomials(4)[24]
    t = Q(i,50)
    assert (t,h,ha,hb) == (Q(1,2),10,5,10)
    w = Q(24809,100000)
    m = 3*w
    assert 0 < e < Q(1,2) and 0 < m < min(1, a0, b0)
    assert w**3*h > (5*(a1+b1*t)/16)**4
    assert w**2*min(ha,hb) > ((a1+b1*t)/3)**3
    u,v = (a1-m)/4,(b1-m)/4
    assert 0 < min(u,v) and Q(3,20) <= v/u <= 5
    bounds,gap = thresholds(4,u,v,m,True)
    tau = Q(1,50000)
    assert bounds == [Q(4729,100000),Q(5097,100000),Q(6899,100000),Q(76819,1200000)]
    assert (gap-4*tau,1-m-2*u-2*tau) == (Q(1941,100000),Q(15319,120000))
    return {"thresholds":list(map(str,bounds)),"gap_minus_4tau":str(gap-4*tau),"1_minus_m_minus_2u_minus_2tau":str(1-m-2*u-2*tau)}


def main():
    src = (directory / "12-certificate.tex").read_text()
    dst = translation.read_text()
    def blocks(tex):
        return re.findall(r"\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}", tex, re.S)
    assert blocks(src) == blocks(dst)
    src_blocks = blocks(src)
    assert len(src_blocks) == 2
    for pattern in [r"\\(?:label|ref|eqref)\{[^}]+\}",r"\$[^$]*?\$"]:
        assert re.findall(pattern,src) == re.findall(pattern,dst)

    # Add a single observer between two existing statements for a per-cell comparison.
    first = src_blocks[0]
    observe = "        least = min(least, gap)"
    assert first.count(observe) == 1
    ns = {"observed": {}}
    exec(compile(first.replace(observe,"        observed[d,z] = (t,w,gap)\n"+observe), "upstream_observed", "exec"),ns)
    exec(compile(src_blocks[1], "upstream_quartic_extension", "exec"),ns)

    table = (directory / "10-parameters.tex").read_text()
    table_rows = re.findall(r"^ (\d) & (\d+) & (\d+) & \$([\d/]+)\$ & \$([\d/]+)\$",table,re.M)
    assert [int(row[0]) for row in table_rows] == list(range(4,9))
    rows, hashes = [], hashlib.sha256()
    for dd, zz, nn, stop_div, target_gap in table_rows:
        d = int(dd)
        k = d-2
        candidates = polynomials(d)
        by_cell = []
        for z in range(K,2*K):
            # Clear the denominators in z/K(1-kz/(Kd)) < 2495/10000.
            if 10000*z*(K*d-k*z) < 2495*K*K*d:
                break
            t,w,gap = ordinary_row(d,z,candidates)
            assert (t,w,gap) == ns["observed"][d,z]
            by_cell.append((gap,z))
            hashes.update(f"{d},{z},{t},{w},{gap}\n".encode())
        else:
            raise AssertionError("No stopping index")
        smallest, first_at = min(by_cell)
        assert (z,len(by_cell),Q(z,K),smallest) == (int(zz),int(nn),Q(stop_div),Q(target_gap))
        rows.append({"degree":d,"intervals":len(by_cell),"stop":z,"min_gap":str(smallest),"first_min_at_z":first_at})
    result = {
        "degree_table":rows, "intervals_compared_cell_by_cell":len(ns["observed"]),
        "endpoint_derivative_checks":derivative_checks(), "quartic_extension":quartic_extension(),
        "sha256_per_interval_csv_lines_d_z_t_w_gap":hashes.hexdigest(),
        "sha256_unchanged_verbatim_payloads":[hashlib.sha256(b.encode()).hexdigest() for b in src_blocks],
        "labels_refs_inline_math":"preserved in order",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
