"""Create the Lean instances for selected high-anchor records and their joins.

Run from the Lean package root. The data directory contains the optimizer's
triangle-anchors.rows and one small binary per row.
"""
import argparse
from pathlib import Path
import shutil

def write(path, body):
    if not path.exists() or path.read_text()!=body:
        path.write_text(body)

def emit(root, stage, row):
    h,end,z,Y,M,E,B,T,F,G,dp,dq,count,top,margin=row
    src=stage/f'triangle-geom-{h}.bin'
    dst=root/'dyadic-data'/src.name
    if src!=dst and (not dst.exists() or dst.read_bytes()!=src.read_bytes()):
        shutil.copyfile(src,dst)
    sample=stage/f'triangle-refund-{h}.bin'
    stored=root/'dyadic-data'/sample.name
    if sample.is_file() and stored.resolve()!=sample.resolve() and (not stored.is_file() or stored.read_bytes()!=sample.read_bytes()):
        shutil.copyfile(sample,stored)
    folder=root/'LegendreP2'/'DyadicTerminal'
    folder.mkdir(exist_ok=True)
    prefix=((z+255)//256)*256
    write(folder/f'Front{h}.lean',f'''module

public import LegendreP2.DyadicGeomReplay
public import LegendreP2.ScoredModel.Prefix{prefix}

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.Late.Terminal.H{h}
open Geometric Unclipped
set_option maxRecDepth 100000
set_option maxHeartbeats 0
unclippedFrontModel {z},7238 as model
certifyGeometricFront {4*h},{z},{Y},7238 from "{src.name}" via model as front

end LegendreP2.DyadicBlockMachine.Trace.Late.Terminal.H{h}
''')
    module='DyadicMesh14432Prefix' if top<=1037 else 'DyadicMesh14432'
    pre='Sub1037.' if top<=1037 else ''
    ws='Master14432.Through1037.atCut' if top<=1037 else 'Master14432.atCut'
    combine=pre+'combine'
    if 1037<top<=1453:
        ceiling=next(c for c in (1141,1245,1349,1453) if top<=c)
        module=f'DyadicMeshThrough{ceiling}'
        ws=f'cut{ceiling}.point'
        combine=f'cut{ceiling}.amounts'
    write(folder/f'Refund{h}.lean',f'''module

public import LegendreP2.DyadicMeshReceipt

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.MeshRefund.TerminalRefund.H{h}
open Fine.Window.Refund
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def source : Mesh := ⟨14432,28913,725,{top},{4*h},{4*h},{z},{Y},{4*h}⟩
def samples : List Receipt := refundReadings% "triangle-refund-{h}.bin"
def rectangles := samples.map Receipt.box

theorem boxes : rectangles.all (validBox source)=true ∧ rectangles.IsChain Rect.Before := by decide +kernel
theorem amounts : Receipt.sums source samples {F} {G} := by decide +kernel

end LegendreP2.DyadicBlockMachine.Trace.MeshRefund.TerminalRefund.H{h}
''')
    write(folder/f'Band{h}.lean',f'''module

public import LegendreP2.{module}
public import LegendreP2.DyadicTriangleRows
public import LegendreP2.DyadicTerminal.Front{h}
public import LegendreP2.DyadicTerminal.Refund{h}

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.MeshRefund.Window14432.H{h}
open Fine Fine.Window Fine.Window.Refund DoubleMark
set_option maxHeartbeats 0
set_option maxRecDepth 160000

open TerminalRefund.H{h} (source samples rectangles boxes)

private theorem window : baseTail source ({ws} {z}) {B} {T} := by decide +kernel
private theorem values : samples.all (Receipt.agrees source {ws})=true := by decide +kernel

abbrev row := TriangleRows.row{h}

theorem amounts : row.Amount := by
  intro C hd theta n hn lo k
  change Physical n {4*h} {Y} ({4*h}+k) {B} {T} ({F}+{G}*k)
  exact {combine} (h:={h}) (z:={z}) (top:={top}) hd theta hn lo (by decide) (by decide)
    rectangles window boxes (Receipt.reads TerminalRefund.H{h}.amounts values) k

theorem covered : Covered {h} {end} :=
  row.span TriangleRows.ok{h} Late.Terminal.H{h}.front amounts

end LegendreP2.DyadicBlockMachine.Trace.MeshRefund.Window14432.H{h}
''')

def joined(rows):
    if len(rows)==1: return f'h{rows[0][0]}'
    cut=len(rows)//2
    return f'(consecutive {joined(rows[:cut])} {joined(rows[cut:])})'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage',type=Path);args=p.parse_args()
    root=Path.cwd()
    stage=args.stage.resolve()
    rates=[list(map(int,l.split())) for l in (stage/'triangle-anchors.rows').read_text().splitlines()]
    for r in rates:emit(root,stage,r)
    if rates and rates[-1][1]==3608:
        if rates[0][0]!=1837 or any(l[1]!=r[0] for l,r in zip(rates,rates[1:])):raise ValueError('incomplete anchor ranges')
        dest=root/'dyadic-data'/'triangle-anchors.rows'
        if dest.resolve()!=stage/'triangle-anchors.rows':
            shutil.copyfile(stage/'triangle-anchors.rows',dest)
        field=root/'LegendreP2'
        ns='LegendreP2.DyadicBlockMachine.Trace.MeshRefund'
        interface='''module

public import LegendreP2.DyadicMeshSpan

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Trace.MeshRefund
open DoubleMark

/-- The three physical mass estimates for one fixed sieve and every larger upper height. -/
def Band.Amount (r : Band) : Prop :=
  ∀{C : ℝ}, Cutpoints.Dusart56 C → DyadicPrimeMass.Theta4 → ∀{n : ℕ}, 0<n →
    ((4*r.start:ℕ):ℝ)≤score (n^2+2*n) →
    ∀k, Physical n (4*r.start) r.Y (4*r.start+k) r.base r.tail (r.refund+r.growth*k)

namespace TriangleRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
        for r in rates:
            name=f'row{r[0]}'
            interface+=f'def {name} : Band := ⟨'+','.join(map(str,r[:10]))+'⟩\n'
            interface+=f'theorem ok{r[0]} : {name}.ok=true := by decide +kernel\n\n'
        interface+='inductive Selected : Band → Prop where\n'
        for r in rates:
            interface+=f'  | h{r[0]} : Selected row{r[0]}\n'
        write(field/'DyadicTriangleRows.lean',interface+'\nend TriangleRows\nend '+ns+'\n')
        prices='module\n\npublic import LegendreP2.DyadicTriangleRows\npublic import LegendreP2.DyadicTriangle1837\n'
        prices+=''.join(f'public import LegendreP2.DyadicTerminal.Front{r[0]}\n' for r in rates)
        prices+=f'\n@[expose] public section\n\nnamespace {ns}\nopen TriangleRows\n\n'
        prices+='theorem triangle_of_amounts (physical : ∀r, Selected r → r.Amount) : Covered 1837 3608 := by\n'
        for r in rates:
            h=r[0]
            prices+=f'  have h{h} := row{h}.span ok{h} Late.Terminal.H{h}.front (physical _ .h{h})\n'
        prices+='  exact '+joined(rates)+'\n\nend '+ns+'\n'
        write(field/'DyadicTrianglePrices.lean',prices)
        write(field/'DyadicTriangle3608.lean','module\n\npublic import LegendreP2.DyadicTrianglePrices\n'+
              ''.join('public import LegendreP2.DyadicTerminal.Band%d\n'%r[0] for r in rates)+
              f'\n@[expose] public section\n\nnamespace {ns}\n\n'+
              'theorem triangle_1837_3608 : Covered 1837 3608 := by\n  apply triangle_of_amounts\n  intro r selected\n  cases selected with\n'+
              ''.join(f'  | h{r[0]} => exact Window14432.H{r[0]}.amounts\n' for r in rates)+
              '\ntheorem triangle_1825_3608 : Covered 1825 3608 :=\n  consecutive Beyond1800.covered triangle_1837_3608\n'+
              f'\nend {ns}\n')

if __name__=='__main__':main()
