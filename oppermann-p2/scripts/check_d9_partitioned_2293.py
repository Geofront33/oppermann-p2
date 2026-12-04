#!/usr/bin/env python3
"""Reproduce the two shared D8 chords on the 2359/2360 physical panels."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache, partial
from fractions import Fraction
import csv
import json
import runpy
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))
import check_d9_compact_cell as compact
from check_d9_compact_band import PanelReadout
from check_dyadic_profile import square_debit
from check_second_d9_weighted_cells import rectangle
from scripts.check_d9_signed_chord import ROUTE_MIRROR
from scripts.retune_d9_compact_marker_levels import candidate_prices, score_endpoints, price
from scripts.select_d9_shared_profiles import marker_plan

START, STOP = 2293, 2354
MOTHER = (2359, 2360)
ROOT = PROJECT / 'data/compact-d9/bands'
ARCHIVES = tuple(ROOT/name for name in ('2293-2301', '2301-2309', '2309-2317', '2317-2325',
                                       '2325-2333', '2333-2340', '2340-2347', '2347-2354', '2354-2360'))
ROUTE = runpy.run_path(str(ROUTE_MIRROR))['route_price']
PLANS = [marker_plan(path/'plan') for path in ARCHIVES]
PROFILES = {}
for archive in ARCHIVES:
    with (archive/'plan/pairs.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            key = int(row['p']), int(row['q'])
            PROFILES.setdefault(key, {})[int(row['level']), int(row['penalty'])] = row


def lerp(a, left, right, v, w):
    return Fraction((right-a)*v+(a-left)*w, right-left)


class Cut:
    def __init__(self, cutoff, trim, work, programs, radius=0, ordinary=False):
        self.z = z = cutoff
        self.y = trim
        self.work = work
        self.radius = radius
        self.rectangle_price = rectangle if ordinary else partial(price,separate_modes=True)
        engine, self.models, physical, self.weighted = programs
        self.markers = compact.profiles(engine, z, compact.marker_orders_at(work,z), z, 1, 1)
        self.panels = {a%2: (a, *compact.physical_rows(work,physical,a,z,width_cap=2*compact.MASTER+49)) for a in MOTHER}
        compact.geometry.Z = z

    def view(self, a):
        mother,w,words = self.panels[a%2]
        return PanelReadout(w, words, 2*(mother-a))

    def trim(self, a):
        return self.y + (a-START)//2

    @cache
    def physical(self, a):
        view = self.view(a)
        j,y = a+1,self.trim(a)
        assert 2*y <= j < 3*y and j <= self.z+2*y and 4*y < view.width
        compact.fine.WIDTH = view.width
        return compact.Q-view[view.width], compact.fine.fine_physical_refunds(view,self.z,0,j,self.z,y)

    def refund(self, lo, hi):
        endpoints = score_endpoints(lo, hi-lo)
        paid = {a:self.physical(a)[1] for a in endpoints}
        common = set.intersection(*(set(known) for known in paid.values()))
        pair_options = {}
        weights = (1,1,2,2)
        for (p,q), entries in sorted(PROFILES.items()):
            if not (p <= 66 and 4*(p+1) >= self.z and lo+1-self.trim(lo)>4*(p+q+2)+16):
                continue
            options = []
            for (level, penalty), row in entries.items():
                error, *support = self.models[penalty][4*(p+1), level]
                density = [min(compact.fraction(623,1000), word) for word in support]
                code, initial_spatial, _ = ROUTE(lo,p,q,level,density,self.z)
                branch = []
                for a in endpoints:
                    _,space,_ = ROUTE(a,p,q,level,density,self.z,code)
                    y = self.trim(a)
                    terms = list(compact.analytic_refund_terms(p,q,error,a+1,y,self.z))
                    branch.append([(mass-space)*weight//(den*y) for mass,weight,den in terms])
                refunds, route = [0]*4, code
                for i in (0,1):
                    for k,(x,y) in enumerate(zip(branch[i],branch[i+2],strict=True)):
                        if weights[i]*x+weights[i+2]*y>0:
                            refunds[i]+=x
                            refunds[i+2]+=y
                            route|=1<<(46+31*i+k)
                score = sum(x*y for x,y in zip(weights,refunds,strict=True))
                checked = row | {'error':str(error),'spatial':str(initial_spatial)}
                checked.update({f'profile_{i}':f'{3 if word<original else 0},{word}'
                                for i,(word,original) in enumerate(zip(density,support,strict=True),1)})
                options.append((score, refunds, route, checked))
            score, refund_values, route, row = max(options,key=lambda item:item[0])
            if score <= 0:
                continue
            pair_options[p,q] = refund_values, route, row
        physical_set=set()
        for p,q in common:
            if not (4*(q+1)<=self.trim(lo) and 4*(p+q+2)<lo+1-self.trim(lo)):
                continue
            if 16*(p+1)+16*(q+1)>=min(self.view(lo).width,self.view(lo+1).width):
                continue
            potential = pair_options.get((p,q),([0]*4,))[0]
            guaranteed = [paid[a][p,q] for a in endpoints[:2]]+[
                int(Fraction(self.trim(a0)*paid[a0][p,q],self.trim(a)) *
                    (1+Fraction(4*(self.trim(a)-self.trim(a0)),4*(a0+1-self.trim(a0))-16*(p+q)-2)))-256
                for a0,a in zip(endpoints[:2],endpoints[2:],strict=True)]
            if sum(w*x for w,x in zip(weights,guaranteed,strict=True))>sum(w*x for w,x in zip(weights,potential,strict=True)):
                physical_set.add((p,q))
                pair_options.pop((p,q),None)
        analytic = {a:self.trim(a)*sum(v[0][i] for v in pair_options.values()) for i,a in enumerate(endpoints)}
        charged={}
        for phase in (0,1):
            a0,a1 = endpoints[phase],endpoints[phase+2]
            y0=self.trim(a0)
            principal=y0*sum(paid[a0][key] for key in physical_set)
            slope=4*sum(Fraction(y0*paid[a0][p,q],4*(a0+1-y0)-16*(p+q)-2) for p,q in physical_set)
            for a in range(a0,a1+1,2):
                y=self.trim(a)
                charged[a]=principal+(y-y0)*slope-(256*len(physical_set)*y if a!=a0 else 0)+lerp(a,a0,a1,analytic[a0],analytic[a1])
        return charged, analytic, pair_options, physical_set

    @cache
    def marks(self, lo, hi, last_mark):
        scores=score_endpoints(lo,hi-lo)
        plans = {i:[plan[i] for plan in PLANS if i in plan] for i in range(self.z//4,last_mark+1)}
        if any(not xs for xs in plans.values()):
            raise ValueError('missing marker level')
        options = list(candidate_prices(self.markers,plans,lo,hi-lo,self.z,self.trim(lo),self.radius,
                                        self.rectangle_price))
        rough = {a:self.physical(a)[0] for a in range(lo,hi)}
        projected={}
        for phase in (0,1):
            left,right=scores[phase],scores[phase+2]
            first,last=self.trim(left),self.trim(right)
            step=min(rough[a+2]-rough[a] for a in range(left,right,2))
            late=self.view(right)
            start=4*(last_mark+1)
            def word(y,d,first_q):
                value=0
                for u in range(4):
                    c=compact.Q+late[4*(last-d)+u+1]
                    b=4*(y-d)+u
                    delta=Fraction(4*d-u,4)
                    l=69*(4*first_q+u)//1600
                    mass=compact.Q*((delta-Fraction(1,8))/b+(Fraction(1,12)-delta/2)/b**2+delta/(3*b**3))
                    mass+=last*(Fraction(650*compact.Q,l**5)+4)
                    value+=max(0,mass)*Fraction(c,compact.Q)+last*(1+Fraction(c,compact.Q))
                return value
            leading=[sum(word(y,d,first-d) for d in range(1,first-start+1)) for y in (first,last)]
            extras=[word(start+d,d,start) for d in range(first-start+1,last-start+1)]
            added=max(sum(extras[:k])/k for k in range(1,len(extras)+1))
            for a in range(left,right+1,2):
                y,j=self.trim(a),a+1
                gross=(rough[left]+(y-first)*step)*(3*y-j)-2*y
                marked=lerp(a,left,right,*leading)+(y-first)*added
                if a in (left,right):
                    view=self.view(a)
                    compact.fine.WIDTH=view.width
                    marked=y*sum(compact.fine.fine_mark_bound(view,0,4*i,min(y,4*(i+1)),y,self.weighted)
                                 for i in range(last_mark+1,(y-1)//4+1))
                    gross=rough[a]*(3*y-j)-2*y
                projected[a]=gross-marked-y*square_debit(a,self.z)
        return options, projected

    def proof_inputs(self, output, result, recipes, pairs, physical):
        start,stop = result['start'],result['end']
        target = output / f'{start}-{stop}'
        common = target / 'common'
        common.mkdir(parents=True,exist_ok=True)
        boxes = sorted(set(pairs)|physical)
        ordered = sorted(pairs.items())
        with (common/'pairs.tsv').open('w') as stream:
            writer = csv.DictWriter(stream, fieldnames=list(ordered[0][1][2]),
                                    delimiter='\t',lineterminator='\n')
            writer.writeheader()
            writer.writerows(values[2] for _,values in ordered)
        global_receipts = {
            'anchor':start,'upper':stop,'cutoff':self.z,'trim':self.trim(start),'panel_heights':MOTHER,
            'pair_boxes':boxes,'physical_boxes':sorted(physical),'pair_max_gap':result['pair_max_gap'],
            'analytic_endpoints':result['analytic_endpoints'],
            'routes':[(p,q,str(values[1])) for (p,q),values in ordered],
            'physical_receipts':[[[p,q,self.physical(a)[1][p,q]] for p,q in sorted(physical)]
                                 for a in (start,start+1)]
        }
        (common/'summary.json').write_text(json.dumps(global_receipts,indent=2)+'\n')
        word_budget = result['budget']
        mark_end = result['mark_end']
        first_mark = mark_end+1
        first = self.z//4
        marked_columns = first_mark-first
        margin_at = {a:margin for margin,a,_,_ in result['rows']}
        for lo,hi,_,chosen in recipes:
            local = target/f'{lo}-{hi}'
            local.mkdir(exist_ok=True)
            with (local/'markers.tsv').open('w') as stream:
                writer = csv.writer(stream,delimiter='\t',lineterminator='\n')
                for _,rows in chosen:
                    writer.writerows(rows)
            pair_link = local/'pairs.tsv'
            if not pair_link.is_file():
                pair_link.symlink_to('../common/pairs.tsv')
            gross_rows,mark_receipts,tapes = [],[],[]
            endpoints = score_endpoints(lo,hi-lo)
            analytic = {a:[costs[i] for costs,_ in chosen] for i,a in enumerate(endpoints)}
            exact = {}
            for a in range(lo,hi+1):
                view = self.view(a)
                j,y = a+1,self.trim(a)
                compact.fine.WIDTH = view.width
                row = compact.cell_summary(a,j,y,self.z,view,[],[])
                row.update(width=view.width,rough=compact.Q-view[view.width],square_anchor=a)
                gross_rows.append(row)
                if a in analytic:
                    mark_receipts.extend((a-lo,i,value,1) for i,value in enumerate(analytic[a],first))
                    mark_receipts.extend((a-lo,i,compact.fine.fine_mark_bound(view,0,4*i,min(y,4*(i+1)),y,self.weighted),0)
                                         for i in range(first_mark,(y-1)//4+1))
                    exact[a-lo] = {'trim':y,'marks':analytic[a],'pairs':[],'cost':y*sum(analytic[a])}
            for left,right in zip(endpoints[:2],endpoints[2:],strict=True):
                view = self.view(right)
                first_score = 4*first_mark
                last_trim = self.trim(right)
                tape = sum(view[4*(q+1)]<<(160*i) for i,q in enumerate(range(first_score,last_trim)))
                tapes.append(dict(a=left,panel=self.panels[right%2][0],start=view.shift//4+first_score+1,
                                  count=last_trim-first_score,tape=hex(tape)))
            local_summary = dict(anchor=lo,upper=hi,cutoff=self.z,trim=self.trim(lo),panel_heights=[hi-1,hi],
                                 marker_shapes=marked_columns,pair_shapes=len(pairs),pair_boxes=boxes,
                                 exact_registry=True,rows=gross_rows)
            growth = [min(self.physical(a+2)[0]-self.physical(a)[0] for a in range(left,right,2))
                      for left,right in zip(endpoints[:2],endpoints[2:],strict=True)]
            direct = [8*(row[1]+row[2])-a for _,cells in chosen for row in cells[:-1]
                      if row[3] and row[4]==0 for a in (lo,hi-1)]
            local_cells = sum(len(cells)-1 for _,cells in chosen)
            marker_data = dict(anchor=lo,upper=hi,cutoff=self.z,trim=self.trim(lo),slack=word_budget,
                               marker_columns=marked_columns,marker_rectangles=local_cells,pair_profiles=len(pairs),
                               direct_exponents=[min(direct),max(direct)] if direct else [],
                               min_after=min(margin_at[a] for a in range(lo,hi)),rough_growth_per_trim=growth,
                               endpoint_costs={a:dict(mark=sum(values),signed_refund=0,cost=self.trim(a)*sum(values))
                                               for a,values in analytic.items()})
            files = {'summary':local_summary,'signed-chord':marker_data,'endpoint-components':exact,'mark-tapes':tapes}
            for name,values in files.items():
                (local/f'{name}.json').write_text(json.dumps(values,indent=2)+'\n')
            with (local/'mark-readouts.tsv').open('w') as stream:
                writer = csv.writer(stream,delimiter='\t',lineterminator='\n')
                writer.writerow(('k','i','bill','analytic'))
                writer.writerows(mark_receipts)
            (local/'pair-readouts.tsv').write_text('k\tp\tq\tbill\tanalytic\n')

    def check(self, edges, last_mark, budget=95_000_000, output=None, proof_inputs=None):
        if any((a-START)%2 for a in edges[:-1]):
            raise ValueError('Every marking block must start on the reference parity')
        rebates,analytic,pairs,physical=self.refund(edges[0], edges[-1])
        overall, recipes = [], []
        for lo,hi in zip(edges,edges[1:]):
            options, projected=self.marks(lo,hi,last_mark)
            scores=score_endpoints(lo,hi-lo)
            trial=((1,1,1,1),(1,1,2,2),(2,1,2,2),(1,1,4,4),(1,2,2,4),(1,1,8,8),(0,0,1,1))
            def check_weights(weights):
                chosen = [min(choices,key=lambda t:sum(w*v for w,v in zip(weights,t[0],strict=True))) for _,choices in options]
                mark = {a:self.trim(a)*sum(row[0][i] for row in chosen) for i,a in enumerate(scores)}
                rows=[]
                for a in range(lo,hi):
                    phase=(a-lo)%2
                    marker=lerp(a,scores[phase],scores[phase+2],mark[scores[phase]],mark[scores[phase+2]])
                    remain=(projected[a]+rebates[a]-marker)//self.trim(a)-budget
                    rows.append((remain,a,int(marker//self.trim(a)),int(rebates[a]//self.trim(a))))
                return min(rows), rows, chosen, weights
            _,rows,chosen,weights=max(map(check_weights,trial),key=lambda r:r[0])
            overall.extend(rows)
            recipes.append((lo,hi,weights,chosen))
        worst = min(overall)
        result=dict(Z=self.z,start=edges[0],end=edges[-1],edges=edges,Y=self.y,budget=budget,mark_end=last_mark,
                    worst=worst,rows=overall,analytic_endpoints=analytic,analytic_shapes=len(pairs),physical_boxes=len(physical),
                    weights=[item[2] for item in recipes])
        per_box = 10_000
        norm_cap = (309*self.z+499)//500
        gap_cap = max(a+1-self.trim(a)-4*(p+q+2) for a in analytic for p,q in pairs)
        spatial_cap = 105*((62*self.z+99)//100)+1
        if (spatial_cap*Fraction(4*gap_cap+30,4*self.trim(edges[0]))+31) > per_box:
            raise ValueError('The common pair rounding allowance is too small')
        marker_counts = [sum(len(cells)-1 for _,cells in chosen) for _,_,_,chosen in recipes]
        marker_allowance = max(33*norm_cap*count+4356*(last_mark-self.z//4+1) for count in marker_counts)
        pair_allowance = per_box*len(pairs)
        if marker_allowance+pair_allowance > budget:
            raise ValueError('The checked shape does not fit the chosen rounding budget')
        result.update(mother_panels=MOTHER, marker_counts=marker_counts, marker_allowance=marker_allowance,
                      pair_allowance=pair_allowance, pair_max_gap=gap_cap)
        if proof_inputs is not None:
            if worst[0]<=0:
                raise ValueError('A formal input must have positive numerical margin')
            self.proof_inputs(proof_inputs,result,recipes,pairs,physical)
        if output is not None and worst[0]>0:
            key=f'{self.z}-{self.y}-{last_mark}-'+'-'.join(str(x) for x in edges)
            target=output/key
            target.mkdir(parents=True,exist_ok=True)
            (target/'scout.json').write_text(json.dumps(result,indent=2)+'\n')
            (target/'physical.json').write_text(json.dumps(sorted(physical))+'\n')
            (target/'routes.tsv').write_text(''.join(f'{p}\t{q}\t{values[1]}\n' for (p,q),values in pairs.items()))
            with (target/'pairs.tsv').open('w') as file:
                cols=list(next(iter(pairs.values()))[2]); w=csv.DictWriter(file,fieldnames=cols,delimiter='\t',lineterminator='\n')
                w.writeheader(); w.writerows(values[2] for values in pairs.values())
            for lo,hi,weights,chosen in recipes:
                with (target/f'markers-{lo}-{hi}.tsv').open('w') as file:
                    for _,rows in chosen:
                        for row in rows:
                            print(*row,sep='\t',file=file)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='also write the selected marker shapes and pair routes')
    parser.add_argument('--proof-inputs', type=Path, help='write the proof generators’ inputs')
    parser.add_argument('--check', type=Path, help='compare the replay with the retained JSON')
    parser.add_argument('--edges', type=int, nargs='+', action='append',
                        help='first score, marking boundaries and exclusive final score of a D8 chord')
    parser.add_argument('--cutoff', type=int, default=240)
    parser.add_argument('--initial-trim', type=int, default=1119, help='trim at score 2293')
    parser.add_argument('--last-mark', type=int, default=263)
    parser.add_argument('--level-radius', type=int, default=0)
    parser.add_argument('--ordinary-d7', action='store_true')
    args = parser.parse_args()
    intervals = args.edges or ((2293,2309,2325),(2325,2341,2354))
    if any(len(edges)<2 or any(b-a<4 for a,b in zip(edges,edges[1:])) for edges in intervals):
        parser.error('Each marking block needs at least two scores of each parity')
    if args.level_radius < 0 or args.level_radius%4:
        parser.error('The level radius must be a nonnegative multiple of four')
    with TemporaryDirectory(prefix='opp-shared2293-') as directory:
        work = Path(directory)
        cutoff = Cut(args.cutoff,args.initial_trim,work,compact.setup(work),args.level_radius,args.ordinary_d7)
        result = [cutoff.check(edges,args.last_mark,output=args.output,proof_inputs=args.proof_inputs)
                  for edges in intervals]
    payload = json.dumps(result,indent=2)+'\n'
    if args.check is not None:
        if args.check.read_text() != payload:
            raise ValueError('The replay and the retained JSON differ')
    else:
        sys.stdout.write(payload)


if __name__ == '__main__':
    main()
