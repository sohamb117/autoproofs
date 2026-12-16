"""Prime-side checks for signed ratios using FFT. Requires numpy."""
import numpy as np
from forest_trace import character_table_transform as ft
for n in range(13,20,3):
    j=n+1
    q=1<<j
    p=np.array([pow(5,k,q) for k in range(q//4)])
    units=np.stack((p,q-p))
    v=np.zeros(q)
    for d in [3,5,7,9,11,13,17,19]:
        v[d]=1 if d==7 else d
        v[pow(d,-1,q)]=-v[d]
    Z=ft(v[units],True)
    d=np.arange(q)
    height=np.ones(q,dtype=int)
    alive=d%32==7
    for _ in range(n):
        alive &= height>0
        height+=3*(d%2)-1
        d=(3*d+1)//2
    for mask in [(height<=0)&(np.arange(q)%32==7),alive&(height==0)]:
        f=mask*(1-2*(d%2))
        c=ft(f[units],False)/(q//2)
        a=c*Z
        size=q//32
        packet=a.reshape(2,8,size).mean(axis=(0,1))
        weights=np.tile(packet,(2,8))
        x=np.zeros(q);x[7]=1
        truth=ft(x[units],True)*ft(mask[units]*1.,False)/(q//2)
        corr=np.fft.ifft2(abs(np.fft.fft2(weights))**2)
        assert np.max(abs(corr-truth))<1e-11
        assert abs(corr.sum()-mask[7])<1e-10
        assert abs(corr[:,2::4].sum()-(mask[7]*1.-mask[7+2**(n-1)])/2)<1e-10
        print(n,mask.sum()//2,'max error',np.max(abs(corr-truth)))
