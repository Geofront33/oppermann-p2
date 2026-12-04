"""Choose consecutive height anchors with integer arithmetic.

Call with the native anchor generator, the paired lane dump for master 14432,
and an output folder. The exported witnesses are checked independently by Lean.
"""
import argparse
from pathlib import Path
from functools import cache
import mmap
import subprocess
import struct
import sys
from time import sleep
from survey_refund_mesh import Q, NORMAL, lower, weighted, up, decay

original_decay=decay
decay=cache(original_decay)
MASTER, WIDTH, FIRST, TOP = 14432, 28913, 725, 1560
GEOMETRIES = ((64,256),(32,128),(16,64),(8,32))
GAPS = (16,24,32,40,48)
ROW_SIZE=2*WIDTH*8


def mesh(words, cumulative, h, z, Y, top, dp, dq, receipts=None):
    off=2*(MASTER-4*h)
    cap=(WIDTH-1-off)//4
    fund=growth=boxes=0
    p=z
    while p<top:
        v=min(p+dp,top);m=cumulative[v]-cumulative[p]
        t=v;q=p
        while t<=cap-v:
            lower_error=words[(2*(v-FIRST)+1)*WIDTH+off+4*(v+t)]
            if lower_error<Q and Y+v+t<4*h:
                diagonal=(p==q)
                second=max(0,m-1) if diagonal else cumulative[t]-cumulative[q]
                n=m*second*(Q-lower_error)*z*NORMAL
                d=Q*Q*v*(NORMAL+65)*Y*(2 if diagonal else 1)
                add=n*(4*h-Y-v-t)//d
                if add:
                    boxes+=1;fund+=add;growth+=n//d
                    if receipts is not None:
                        receipts.extend(struct.pack('<HHHHQ',p,v,q,t,lower_error))
            if t==cap-v: break
            q,t=t,min(cap-v,t+dq)
        p=v
    return fund,growth,boxes


def export_refunds(directory, raw_file, rows, cumulative):
    with raw_file.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        words=memoryview(mm).cast('Q')
        try:
            for row in rows:
                h,_,z,Y,_,_,_,_,F,G,dp,dq,count,top,_=row
                receipts=bytearray()
                result=mesh(words,cumulative,h,z,Y,top,dp,dq,receipts)
                if result!=(F,G,count):
                    raise ValueError(f'refund table mismatch for {h}')
                (directory/f'triangle-refund-{h}.bin').write_bytes(receipts)
        finally:
            words.release()


def extent(h,z,Y,M,E,B,T,F,G):
    fine = up(6*up(Q*124*z,400),Q)
    least=None
    for d in range(1,3610-h):
        end=4*(h+d)
        if not (2*Y<=end<3*Y and end<=z+2*Y): break
        num=B*(Q*(3*Y-end)//Y)//Q-M-up(E*decay(d-1),Q)-T-fine+F+4*d*G
        if num<=0:break
        least=num if least is None else min(least,num)
        if h+d==3608:return h+d,least
    return h+d-1,least


def select(args,h,cumulative):
    z=(404*h+500)//1000
    top=min(TOP,z+192)
    required=(top-FIRST+1)*ROW_SIZE
    while not args.words.exists() or args.words.stat().st_size<required: sleep(2)
    off=2*(MASTER-4*h)
    candidates=[]
    with args.words.open('rb') as file,mmap.mmap(file.fileno(),required,access=mmap.ACCESS_READ) as mm:
        words=memoryview(mm).cast('Q')
        B=Q-words[(2*(z-FIRST)+1)*WIDTH+off]
        for gap in GAPS:
            out=subprocess.check_output([str(args.engine),str(args.data),str(h),str(gap),'-','--geometric'],text=True)
            _,_,Y,M,E=map(int,out.split())
            T=sum(up(weighted(v,Y)*(Q+words[2*(z-FIRST)*WIDTH+off+4*v]),Q) for v in range(4*((Y+3)//4-21)+1,Y+1))
            for dp,dq in GEOMETRIES:
                F,G,boxes=mesh(words,cumulative,h,z,Y,top,dp,dq)
                target,margin=extent(h,z,Y,M,E,B,T,F,G)
                if target>h:
                    candidates.append((h,target,z,Y,M,E,B,T,F,G,dp,dq,boxes,top,margin))
        words.release()
    if not candidates:raise RuntimeError(f'no positive witness at height {h}')
    # Tie-break by the number of actual refund rectangles, then the margin.
    return max(candidates,key=lambda row:(row[1],-row[12],row[-1]))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('words',type=Path)
    p.add_argument('data',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--start',type=int,default=1837)
    p.add_argument('--stop',type=int,default=3608)
    args=p.parse_args()
    args.engine=args.engine.resolve()
    if sys.byteorder!='little':raise ValueError('expected little-endian machine')
    args.output.mkdir(parents=True,exist_ok=True)
    cumulative=[0]
    for i in range(1,WIDTH//4+1):cumulative.append(cumulative[-1]+lower(i))
    h=args.start
    with (args.output/'triangle-anchors.rows').open('w',buffering=1) as out:
        while h<args.stop:
            row=select(args,h,cumulative)
            gap=2*h-row[3]
            wanted=args.output/f'triangle-geom-{h}.bin'
            err=subprocess.check_output([str(args.engine),str(args.data),str(h),str(gap),str(wanted),'--geometric'],text=True)
            if [int(x) for x in err.split()]!=[h,row[2],row[3],row[4],row[5]]:raise RuntimeError('mismatched witness')
            print(*row,file=out)
            h=row[1]
            export_refunds(args.output,args.words,[row],cumulative)

if __name__=='__main__':main()
