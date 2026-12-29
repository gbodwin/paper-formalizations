"""Draw the two panels from the finite edge sets in FigureOne.lean."""
import itertools as it
from html import escape
from pathlib import Path
caption='''Schematic edge accounting for two nested levels. The upper selections
have 9 and 12 edges. Both lower selections initially have 40. Propagating
the upper edges gives totals 9 + 48 = 57 and 12 + 40 = 52. This diagram
illustrates the cost of taking unions. It makes no claim of feasibility
or optimality for a specified input.'''
V=set(range(25))
U={6,7,8,11,12,13,16,17,18}
G={(i,i+1) for i in V if i%5<4}|{(i,i+5) for i in range(20)}
I={(u,v) for u,v in G if {u,v}<=U}
T={(6,12),(7,11),(7,13),(8,12),(11,17),(12,16),(12,18),(13,17),(12,13)}
assert (len(T),len(I),len(G),len(T|G),len(I|G))==(9,12,40,48,40)
ink='#132f42'
sub='#445e6e'
teal='#006d67'
rust='#b74716'
def svg():
    a=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1060 782" width="1060" height="782" font-family="DejaVu Sans, sans-serif" role="img" aria-labelledby="title desc">',
       '<title id="title">Figure 1. Schematic cost of taking unions</title>',
       '<desc id="desc">'+caption.replace('\n',' ')+'</desc>',
       '<rect width="1060" height="782" fill="white"/>']
    def txt(x,y,s,size=16,col=ink,bold=False,align='middle'):
        a.append(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{size}" font-weight="{700 if bold else 400}" fill="{col}">{escape(s)}</text>')
    def line(x,y,u,v,col='#c8d6db',w=1):
        a.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="{col}" stroke-width="{w}"/>')
    def graph(k,P,E,x,y):
        def xy(n):return x+35*(n%5-2),y+35*(n//5-2)
        a.append(f'<g id="{k}">')
        for u,v in sorted(E):
            col=rust if k=='union' and (u,v) in T-G else teal if P==U else sub
            line(*xy(u),*xy(v),col,3 if col==rust else 2.4)
        for v in sorted(P):
            i,j=xy(v)
            a.append(f'<circle cx="{i}" cy="{j}" r="4.6" fill="{ink}"/>')
        a.append('</g>')
    txt(40,41,'FIGURE 1    /    SCHEMATIC',15,teal,True,'start')
    txt(40,85,'How propagation changes the total edge count',31,ink,True,'start')
    line(40,110,1020,110)
    line(530,133,530,500)
    for h,x in enumerate((275,785)):
        txt(x,151,['(a)  Before propagation','(b)  After propagation'][h],21,ink,True)
        for r,j in enumerate((x-119,x+119)):
            txt(j,190,['Rounded-up solution','Comparison solution'][r],16,sub)
            graph(('top' if not r else 'inner')+str(h),U,[T,I][r],j,254)
            txt(j,322,['9 edges','12 edges'][r],17,teal,True)
            special=h and not r
            graph('union' if special else 'grid'+str(h)+str(r),V,G|T if special else G,j,418)
            txt(j,524,'48 edges' if special else '40 edges',17,rust if special else sub,True)
        txt(x,261,'≤',23)
        txt(x,426,'>' if h else '≤',23)
        a.append(f'<rect x="{x-230}" y="548" width="460" height="56" rx="6" fill="#eef5f5"/>')
        txt(x,584,['9 + 40 = 49   <   12 + 40 = 52','9 + 48 = 57   >   12 + 40 = 52'][h],20,ink,True)
    line(41,632,71,632,rust,3)
    txt(84,637,'Eight additional lower edges. The ninth upper edge was already present.',16,sub,False,'start')
    line(40,661,1020,661)
    import textwrap
    for i,s in enumerate(textwrap.wrap(caption.replace('\n',' '),105)):
        txt(40,690+24*i,s,16,ink,False,'start')
    a.append('</svg>')
    return ('\n'.join(a)+'\n').encode()
if __name__=='__main__':
    with Path('Figure1.svg').open('xb') as f:f.write(svg())
