"""Check the actual vector dots in Figure 6 of paper 0762 against its zero formula."""
from itertools import product
from math import acos, exp, pi
from pathlib import Path
import sys
import fitz


def inspect_dots(filename):
    found = []
    with fitz.open(filename) as pdf:
        for page in pdf:
            paths = page.get_drawings()
            dots = [a["rect"] for a in paths if a["type"] in ("f","fs")
                    and .7 < a["rect"].width < 1.1 and .7 < a["rect"].height < 1.1]
            if len(dots) < 70:
                continue
            disks = [a["rect"] for a in paths if a["type"] in ("f","fs")
                     and 140 < a["rect"].width < 160 and 140 < a["rect"].height < 160]
            if len(dots) != 132 or len(disks) != 2:
                raise ValueError((filename,page.number+1,len(dots),len(disks)))
            def middle(rect):
                return complex((rect.x0+rect.x1)/2,-(rect.y0+rect.y1)/2)
            left,right = sorted(disks,key=lambda r: r.x0)
            x = middle(left)
            unit = left.width/20
            if max(abs(middle(right)-x-30*unit),abs(right.width-20*unit),
                   abs(left.height-20*unit),abs(right.height-20*unit)) > .01:
                raise ValueError("disk geometry")
            samples = [(middle(d)-x)/unit for d in dots]
            err = 0
            points = {}
            for m,n,s in product(range(5,27),range(-1,2),(-1,1)):
                z = complex(-m/2,2*pi*n+s*acos(exp(-m/2)/2))
                p = min(samples,key=lambda t: abs(z-t))
                err = max(err,abs(z-p))
                samples.remove(p)
                points[m,n,s]=p
            inside = [(m,n,s) for (m,n,s),p in points.items() if abs(p)<=10]
            ends = [max(m for m,n,s in inside if (n,s)==r) for r in [(1,1),(1,-1),(0,1)]]
            rhs = sum(abs(p-30)<=10 for p in points.values())
            if samples or err > .002 or len(inside)!=72 or ends!=[12,17,19] or rhs:
                raise ValueError((filename,err,len(inside),ends,rhs))
            found.append(points)
            print(Path(filename).name, "page",page.number+1,"dots",len(points),
                  "inside",len(inside),rhs,"ends",ends,"max error",format(err,'.8g'))
    if len(found)!=1:
        raise ValueError((filename,len(found)))
    return found[0]


if __name__=="__main__":
    if len(sys.argv)<2:
        raise SystemExit("Pass the original and/or translated paper PDF filenames.")
    ref=inspect_dots(sys.argv[1])
    for fn in sys.argv[2:]:
        zh=inspect_dots(fn)
        delta=max(abs(ref[k]-zh[k]) for k in ref)
        if delta>.0001:
            raise ValueError(delta)
        print("maximum coordinate change",format(delta,'.8g'))
