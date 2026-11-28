from itertools import combinations, permutations, product
from pathlib import Path
import re,json
W = Path(__file__).resolve().parent
R = W.parents[2]
F = frozenset
def p(i,h): return 1 << (2*(3*i+h)+1)
def neg(t): return ((t & 0x555555) << 1) | ((t & 0xaaaaaa) >> 1)
def bits(t): return [1<<i for i in range(24) if t>>i&1]
def line(*ts): return F(ts)
def php():
 return [line(*(p(i,h) for h in range(3))) for i in range(4)]+[line(neg(p(i,h)),neg(p(j,h))) for h in range(3) for i,j in combinations(range(4),2)]
ax=php()
class Proof:
 def __init__(self):
  self.lines=ax.copy(); self.steps=[]
 def add(self,c,step):
  if c in self.lines: return c
  self.lines.append(c); self.steps.append(step)
  return c
 def cut(self,a,b,t):
  n=set(bits(neg(t)))
  assert t in a and n<=b,(a,b,t)
  return self.add((a-{t})|(b-n),('cut',self.lines.index(a),self.lines.index(b),t))
 def conj(self,a,b,t,u):
  assert t in a and u in b and (t|u).bit_count()<=2
  return self.add((a-{t})|(b-{u})|{t|u},('andIntro',self.lines.index(a),self.lines.index(b),t,u))
 def write(self,fn):
  assert self.lines[-1]==line()
  (W/fn).write_text(json.dumps(self.steps))
def grouping():
 pf=Proof()
 gs=((0,1),(2,3))
 X=[[sum(neg(p(i,h)) for i in pair) for h in range(3)] for pair in gs]
 D={}
 for h in range(3):
  st=[]
  for j in gs[1]:
   a,b=gs[0]
   y=neg(p(j,h))
   st.append(pf.conj(line(neg(p(a,h)),y),line(neg(p(b,h)),y),neg(p(a,h)),neg(p(b,h))))
  D[h]=pf.conj(*st,*(neg(p(j,h)) for j in gs[1]))
 N={}
 for g,(a,b) in enumerate(gs):
  for h,j in combinations(range(3),2):
   k=3-h-j
   v=pf.cut(ax[a],line(neg(p(a,k)),neg(p(b,k))),p(a,k))
   N[g,h,j]=pf.cut(ax[b],v,p(b,k))
 for g in range(2):
  t=pf.cut(D[1],N[g,0,1],X[g][1])
  t=pf.cut(t,N[1-g,1,2],X[1-g][1])
  t=pf.cut(D[2],t,X[1-g][2])
  t=pf.cut(t,N[g,0,2],X[g][2])
  if g==0: u=t
  else: v=t
 t=pf.cut(D[0],u,X[0][0]); pf.cut(t,v,X[1][0]); assert len(pf.lines)==53
 return pf
def existing():
 s=(R/'lean/PEqualNP/Outside/L_pcx_191.lean').read_text(); ls=[]
 def parse(t):
  return [p(int(i),int(h)) if v=='true' else neg(p(int(i),int(h))) for i,h,v in re.findall(r'\(\((\d), (\d)\), (true|false)\)',t)]
 for j in range(55):
  c=re.search(fr'^def c{j} : Clause VV := (.*)$',s,re.M)
  if c: ls.append(line(*parse(c[1])))
  else:
   k=re.search(fr'^def k{j} : KLine VV := (.*)$',s,re.M)[1]
   ls.append(line(*(sum(parse(t)) for t in re.findall(r'\(\{(.*?)\} : KTerm VV\)',k))))
 return ls
def replay(steps):
 pf=Proof()
 for meth,a,b,*ts in steps: (pf.cut if meth=='cut' else pf.conj)(pf.lines[a],pf.lines[b],*ts)
 assert len(pf.steps)==len(steps) and pf.lines[-1]==line()
 return pf
def litstr(t):
 j=t.bit_length()-1; return f'(({j//6}, {j//2%3}), {"true" if j%2 else "false"})'
def tstr(t): return '({' + ', '.join(litstr(u) for u in bits(t))+'} : KTerm VV)'
def showlean(pf,bound,target):
 s=(R/'lean/PEqualNP/Outside/L_pcx_191.lean').read_text()
 # Share the axiom prefix from the checked unit, using only its explicit declarations.
 source=s[:s.index('theorem liftRes')]+s[s.index('def c0'):s.index('def k22')]+s[s.index('def p0'):s.index('def p22')]+s[s.index('set_option maxRecDepth'):s.index('theorem d22')].removesuffix('set_option maxRecDepth 100000 in\n')
 source=source.replace('L_pcx_191','L_pcx_189_bound')+'\nset_option maxRecDepth 100000\n'
 for i,(meth,a,b,*args) in enumerate(pf.steps,22):
  C=pf.lines[i]; st='{' + ', '.join(tstr(t) for t in sorted(C))+'}' if C else '∅'
  source+=f'\ndef k{i} : KLine VV := {st}\ndef p{i} : List (KLine VV) := k{i} :: p{i-1}\n'
  def mem(x):
   return ('List.Mem.tail _ ('*(i-1-x))+'List.Mem.head _'+(')'*(i-1-x))
  source+=f'theorem d{i} : IsResKDerivation 2 ((fun C => kLineOfClause C) \'\' PHP 4 3) p{i} := by\n'
  source+=f'  apply IsResKDerivation.{meth} (C := k{a}) (D := k{b}) d{i-1} ({mem(a)}) ({mem(b)})\n'
  if meth=='cut':
   simp_lemmas = 'Finset.mem_singleton, forall_eq' if args[0].bit_count()==1 else 'Finset.forall_mem_insert, Finset.mem_singleton, forall_eq'
   source+='  · refine ⟨'+tstr(args[0])+', by decide +kernel, by simp, ?_, by decide +kernel⟩\n    simp only ['+simp_lemmas+']\n    decide +kernel\n'
  else:
   source+='  · exact ⟨'+', '.join(tstr(t) for t in args)+', by decide +kernel⟩\n'
   source+=f'  · simp only [k{i}, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]\n    decide +kernel\n'
 source+=f'\ntheorem certified : ∃ π : List (KLine VV), IsResKRefutation 2 (PHP 4 3) π ∧ π.length ≤ {bound} :=\n  ⟨p{i}, ⟨d{i}, List.Mem.head _⟩, by decide +kernel⟩\n\nend PEqualNP.Outside.L_pcx_189_bound\n'
 if bound<=50:
  skeleton=('theorem PEqualNP.Outside.L_pcx_189 : (' + (W/'statement.txt').read_text().strip() + ') := by').split('theorem PEqualNP.Outside.L_pcx_189 :')[-1].split(':= by')[0].strip()
  source+=f'\ntheorem PEqualNP.Outside.L_pcx_189 : {skeleton} := PEqualNP.Outside.L_pcx_189_bound.certified\n'
 target.write_text(source)
if __name__=='__main__':
 pf=grouping();pf.write('grouping53.json');showlean(pf,53,W/'Grouping53.lean')
