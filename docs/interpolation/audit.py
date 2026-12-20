"""Independent replay of Lewis, Interpolation, section 5, in integer / rational arithmetic.

This file uses the two data files only. No imported tower code or witness generation.
Ordinary and selector integrals are evaluated by direct summation of full pieces
and integration of the fractional end bins. No prefix table or row plans.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from collections import Counter
from math import floor, ceil
import csv
import json
import sys

HERE=Path(__file__).resolve().parent
ORIGINAL=HERE/"profile.json"
BASE_DIGEST="911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b"
HEIGHT_DIGEST="9325b28515740fabc994558b3e26906f2c9e1a9198d95fd0f65187d7d050b86f"
LAM=F(58051852769,10**11)
MU=F(580518528100,10**12)
REQUIRED=F(228561,10**18)
N=98304
H=10**24
RATE=1536
COUNT=2048
LEFT=F(-1,2)
RIGHT=F(5,6)
B=F(N,82808)
R=F(36217,N)
G=B-1/(2*R)
K=F(743,100000)
Z=F(40464,82808)
HALF=F(1,2)
THIRD=F(1,3)
EXTRA=F(1,250)
SLOPE=F(113,100)
ORDINARY=F(251,250)
NONORDINARY=F(34,25)

def checked_json(path,digest):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!=digest:
        raise ValueError("Incorrect input digest for "+path.name)
    return json.loads(raw)

def require(condition,why):
    if not condition:
        raise ArithmeticError(why)

def integral(vector,start,end):
    """Integral over a clipped interval, with vector values in units 10^-24."""
    if end<=start:
        return F(0)
    a=(start-LEFT)*RATE
    b=(end-LEFT)*RATE
    require(0<=a<b<=COUNT,"integration domain")
    i,j=floor(a),ceil(b)-1
    if i==j:
        mass=(b-a)*vector[i]
    else:
        mass=sum(vector[i+1:j])+(i+1-a)*vector[i]+(b-j)*vector[j]
    return mass/(RATE*H)

# Enumerate all 118 selector pieces once. Membership is tested separately for
# each interval, including equality of endpoints, in the fine grid coordinates.
def pieces():
    grid=40464
    for width,c in [(10,F(3,5))]*94+[(37,F(6,25)*F(63,64))]*7+[(37,F(19,100)*F(63,64))]*17:
        value=c*B**2*F(width,N)**3/(6*LAM)
        yield grid,grid+width,value
        grid+=width
    require(grid==41404+888,"selector endpoint")

PIECES=tuple(pieces())

def bonus(v,t,p,q):
    """Section 5 lower bound on one branch, before probability weighting."""
    if v>=t:
        return F(0)
    fine_left=ceil(N*v)
    fine_right=floor(N*t)
    result=sum((value for lo,hi,value in PIECES
                if fine_left<=lo and hi<=fine_right),F(0))
    j=min(t,R)
    if j>v:
        result+=F(193,500)*K**3*p*(j**3-v**3)/3
        # Equivalent positive and negative half-interval moment integrals.
        if j>0:
            result+=F(41,625)*K**3*(p*p+q*q)*(j*j-max(v,0)**2)/2
        if v<0:
            result+=F(3,10**6)*K*K*q*(v*v-min(j,0)**2)/2
    return result

def row(number,profile,unit):
    kind,i=divmod(number,COUNT)
    x=F(i-768,RATE)
    y=F(i-767,RATE)
    if kind:
        lo=min(B*x,SLOPE*x)-EXTRA
        hi=max(B*y,SLOPE*y)+2*EXTRA
        width=F(7,500)
    else:
        lo,hi,width=B*x,B*y,K
    cap_lo=min(HALF,lo)
    cap_hi=min(HALF,hi)
    a_low=max(G*y-width,cap_lo-HALF)-THIRD
    a_high=max(G*x+width,cap_hi-HALF)-THIRD
    plus=(max(LEFT,a_high),min(RIGHT,1+a_low,2*THIRD+cap_lo))
    minus=(max(LEFT,2*THIRD-2*cap_lo),min(RIGHT,-2*a_high))
    if lo>=Z:
        return 1,plus,minus,F(27,10**12),F(0),F(1001,1000)
    if hi>=Z:
        return 2,plus,minus,F(0),F(0),NONORDINARY if kind else ORDINARY

    # If the current bin does not cross zero these are the two distances
    # to zero, one of which vanishes. Both vanish on a straddling bin.
    xp=max(x,F(0))
    xn=max(-y,F(0))
    p_bonus=(2*bonus(*plus,xn,xp)+bonus(*minus,2*xp,2*xn))/4
    if kind:
        weight=(F(511,500)+max(B*y,SLOPE*y)-G*y)/2
        upper=min(NONORDINARY,ORDINARY*weight/LAM)
        chord=F(0)
    else:
        sub=profile[64*i:64*i+65]
        require(len(sub)==65,"missing ordinary nodes")
        upper=F(max(sub),unit)+EXTRA
        curvature=F(199,200) if y<=0 else F(5,4)
        loss=curvature/(8*N*N)+F(25,4*N*10**9)
        chord=max(F(0),F(82*min(sub),unit*10**12)-loss)
    return 0,plus,minus,chord,p_bonus,upper

def check():
    profile=checked_json(Path(sys.argv[1]) if len(sys.argv)==2 else ORIGINAL,BASE_DIGEST)
    y=checked_json(HERE/'heights.json',HEIGHT_DIGEST)
    require(len(y)==2*COUNT and all(type(z)==int and 0<=z<=H//100 for z in y),"height constraints")
    w,unit=profile['w_ord'],profile['unit']
    require(F(profile['lam'])==LAM and len(w)==89617 and unit==37000000000000000,"profile constants")
    require(all(type(z)==int and 0<z<=unit for z in w),"profile ordinates")
    v0,v1=y[:COUNT],y[COUNT:]
    choices=[v0,v1,[min(a,b) for a,b in zip(v0,v1)]]
    records=[]
    gaps=[]
    counts=Counter()
    rate_fail=0
    no_gain_fail=0
    for idx in range(2*COUNT):
        typ,jp,jm,h,p,u=row(idx,w,unit)
        counts[f"{idx//COUNT}->{typ}"]+=1
        mass=(2*integral(choices[typ],*jp)+integral(choices[typ],*jm))/4
        height=F(y[idx],H)
        residual=h+p+mass-(MU-LAM)*u-MU*height
        require(isinstance(residual,F) and residual>REQUIRED,"residual "+str(idx))
        gaps.append(residual)
        if residual<=(u+height)/10**11:
            rate_fail+=1
        if residual<=h+p:
            no_gain_fail+=1
        records.append((idx,typ,residual.numerator,residual.denominator,floor(10**18*residual)))
    minimum=min(gaps)
    require(gaps.index(minimum)==0 and floor(10**18*minimum)==228561,"published floor and location")
    require(rate_fail>0 and no_gain_fail>0,"negative controls unexpectedly pass")
    output=HERE/'residuals.csv'
    with output.open('w',encoding='ascii',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(('index','child_0_ordinary_1_other_2_minimum','numerator','denominator','floor_times_1e18'))
        writer.writerows(records)
    summary={'source_revision':'e17dfad0403a4ed5328a4df5310d5992dd9a7b61','profile_sha256':BASE_DIGEST,
      'heights_sha256':HEIGHT_DIGEST,'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
      'residuals_sha256':sha256(output.read_bytes()).hexdigest(),'checked':len(gaps),
      'threshold':str(REQUIRED),'strictly_above_threshold':sum(x>REQUIRED for x in gaps),
      'mu':str(MU),'lambda':str(LAM),'parent_to_child':counts,'minimum':str(minimum),
      'minimum_index':gaps.index(minimum),'minimum_multiplicity':gaps.count(minimum),
      'minimum_floor_scaled_1e18':floor(minimum*10**18),
      'minimum_floor_scaled_1e25':floor(minimum*10**25),
      'nonpositive_if_mu_plus_1e_minus_11':rate_fail,
      'nonpositive_if_H_and_P_zero':no_gain_fail,
      'scope':'Section 5 residuals given pinned profile, heights, selector and error assumptions. No marked sample, analytic or transfer validation.'}
    (HERE/'audit.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='ascii')
    print(json.dumps(summary,indent=2))

if __name__=='__main__':
    check()
