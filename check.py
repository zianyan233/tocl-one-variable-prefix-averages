"""Small exact, adversarial checks; not used by the proof."""
from fractions import Fraction as F
from math import lcm

def basic():
    z = 0
    t = 1
    trace = [(0, 0, "eq")]
    for r, speed in [(21, 60), (F(7, 3), 3420), (7, 228),
                     (14, 95), (F(7, 2), 760)]:
        start = t
        for k in range(1, start+1):
            z += 1140
            t += 1
            assert (z < 570*t, z == 570*t) == (k < start, k == start)
            trace.append((1140, 1, "lt" if k < start else "eq"))
        d = (r-2)*start
        assert int(d) == d and d > 0
        for j in range(1, int(d)+1):
            z -= speed
            t += 1
            assert (z > 0, z == 0) == (j < d, j == d)
            trace.append((-speed, 0, "gt" if j < d else "eq"))
            if start == 21 and j == d-1:
                assert z == 3420 and t == 48  # rejects an early halt
        assert t == start*r and z == 0
    assert t == 7**5
    return trace

def offsets(trace):
    # Mixed, shifted and negative slopes. Test both directions.
    a = [F(-2,3), F(5,7)]
    b = [F(13,2), F(-5,2)]
    scale = 2*(a[1]-a[0])/570
    y = prev = z = 0
    for i,(v,j,cmp) in enumerate(trace,1):
        z += v
        c1 = b[j]-a[j]-scale/2
        c0 = b[j]+scale/2
        signs = []
        for e,delta in [(1,2*a[0]+scale*v+c1-prev),(0,c0-c1)]:
            y += delta
            line = a[j]*(2*i-e)+b[j]
            assert y != line
            signs.append(y >= line)
            assert (not (y <= line)) == signs[-1]
        prev = c0
        assert signs == [z > j*570*i, z >= j*570*i]
        assert signs == {"lt":[False,False], "eq":[False,True],
                         "gt":[True,True]}[cmp]

def bits():
    # Complete physical bit chains, including root, for incB; decB.
    low, high, K, P = F(1,3), F(1,2), 2, 11
    u = (K*high-low)/(K-1)
    R = [3*P, F(P,3)]
    down = [(r*low-K*high)/(r-K) for r in R]
    M = lcm(*(x.denominator for x in (u,low,high,*down)))
    t = z = 0
    def block(x, c, expected):
        nonlocal t, z
        ones = int(M*x)
        assert ones == M*x and 0 < ones < M
        for j in range(1,M+1):
            t += 1
            z += int(j > M-ones)
            if j == M-1:
                first = z >= c*t
        assert (first,z >= c*t) == expected
    block(low,low,(False,True))
    for r,v in zip(R,down):
        T = t//M
        for k in range(1,T+1):
            block(u,high,(False,k == T))
        d = int((r-K)*T)
        for j in range(1,d+1):
            block(v,low,(j < d,True))
        assert t == M*r*T and z == low*t
    assert t == M*P**2
    return M,t

if __name__ == '__main__':
    assert __debug__
    trail = basic()
    offsets(trail)
    print("integer simulation + two-line offsets:",len(trail),"positions; early halt rejected")
    print("bit simulation (block size, bits):",bits())
