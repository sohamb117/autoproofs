"""Heuristic search only. The certificate is independently checked by verify_peak.py."""
from pathlib import Path
def beam(n=5000,width=100):
    states=[(0.,0.,1)]
    for _ in range(n):
        new={}
        for score,x,k in states:
            for e in ((-1,1) if k%2 else (0,)):
                nxt=(3*k+e)//2
                record=(score+e*(e+2*x),2*(e+x)/3,nxt)
                if nxt not in new or new[nxt]>record:
                    new[nxt]=record
        states=sorted(new.values())[:width]
    return states[0][2]
if __name__=='__main__':
    k=beam()
    print('bits',k.bit_length())
    Path(__file__).with_name('peak.hex').write_text(hex(k)+'\n')
