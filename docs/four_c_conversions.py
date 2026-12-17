"""Enclose 4c fixed-rate conversions using only rational arithmetic. Python 3.10+."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import csv

rows = [
    ("Gu #840", "0.580518040", "2.505333822"),
    ("Donahue #860", "0.580518344", "2.505332615"),
    ("Kawane #865", "0.580518375", "2.505332492"),
    ("Donahue #932", "0.580518412", "2.505332346"),
    ("Donahue #946", "0.580518449", "2.505332199"),
    ("NIGHTFALL #1055 (open)", "0.5805184493", "2.505332197002"),
    ("Lewis pre-marked", "0.580518489", "2.505332040"),
    ("Lewis linear slope", "0.580518525", "2.505331897"),
    ("Lewis two-regime", "0.58051852769", "2.505331886"),
    ("Donahue fixed profile", "0.580518527940", "2.505331884971360"),
    ("Donahue joint profile", "0.580518528000", "2.505331884733290"),
    ("Lewis interpolation", "0.580518528100", "2.505331884336507"),
]

def log_bounds(x, n=36):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    low = sum(2*z**k/k for k in range(1,2*n,2))
    return low, low+2*z**(2*n+1)/((2*n+1)*(1-z*z))

digits = 24
scale = 10**digits
def fixed(i):
    return f"{i//scale}.{i%scale:0{digits}d}"

def root_floor(a,b):
    k = isqrt(a*scale**2//1)
    assert k*k < a*scale**2 < b*scale**2 < (k+1)**2
    return k

def run():
    l2, u2 = log_bounds(F(2))
    result = []
    for name, rate, label in rows:
        lo, hi = log_bounds(1/F(rate))
        base2 = root_floor(8*lo/u2, 8*hi/l2)
        natural = root_floor(8*lo,8*hi)
        gap = ("","") if not result else (fixed(prev-base2-1),fixed(prev-base2+1))
        assert not result or prev > base2+1
        assert F(label)*scale >= base2+1, (name, label, fixed(base2))
        result.append((name,rate,label,fixed(base2),fixed(base2+1),
                       fixed(natural),fixed(natural+1),*gap))
        prev = base2
        if name=="Donahue #946":
            table = base2
    assert F("2.085825612784763")*scale >= natural+1
    print("Table to interpolation decrease in C2:",fixed(table-base2-1),fixed(table-base2+1))
    with Path(__file__).with_name("four_c_conversions.csv").open("w",encoding="utf8",newline="") as out:
        w = csv.writer(out,lineterminator="\n")
        w.writerow(("source","lambda","display_C2","C2_low","C2_high","Cnat_low","Cnat_high",
                    "decrease_C2_low","decrease_C2_high"))
        w.writerows(result)

if __name__=="__main__":
    run()
