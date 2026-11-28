from pathlib import Path
import re,sys
d=Path(__file__).parent;src=Path('lean/PEqualNP/Outside/L_meta_9348.lean')
rows=[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
R=[tuple(map(int,l.split()))for l in (d/'maximal.txt').read_text().splitlines()]
v=[int(x)for x in Path(sys.argv[1]).read_text().split()]
pairs=[R[i]for i in v] if len(v)==14 else list(zip(v[::2],v[1::2]))
assert len(pairs)<=14
miss=[]
for i in range(21):
 for j in range(21):
  h=any(a>>i&b>>j&1 for a,b in pairs)
  if (rows[i]>>j)&1:assert not h
  elif not h:miss.append((i,j))
print(len(pairs),'rectangles; missing',miss)
def show(m):return '{'+', '.join(str(i)for i in range(21)if m>>i&1)+'}'
name='PEqualNP.Outside.L_meta_9348'
s='import PEqualNP.Defs\n\nnamespace '+name+'\n\ndef cover : List (Finset (Fin 21) × Finset (Fin 21)) := [\n  '+',\n  '.join('('+show(a)+', '+show(b)+')'for a,b in pairs)+']\n\nend '+name+'\n\n'
existing=Path('lean/PEqualNP/Outside/L_meta_9351.lean').read_text().split('  let L :=',1)[1].replace('L_meta_9351','L_meta_9348')
if not miss:
 assert len(sys.argv)>2 and sys.argv[2]=='full'
 stmt=('theorem '+name+' : ('+(d/'statement.txt').read_text().strip()+') := by').split('theorem '+name+' :',1)[1].split(' := by',1)[0]
 (d/'GeneratedCover.lean').write_text(s+'set_option maxHeartbeats 4000000 in\ntheorem '+name+' :'+stmt+' := by\n  let L :='+existing)
else:
 assert len(miss)<=2 and len(sys.argv)==2
 hole=' ∨ '.join(f'(i = {i} ∧ j = {j})'for i,j in miss)
 w=s+'namespace '+name+'\n\ndef matrix : List ℕ := '+str(rows)+'\n\nset_option maxRecDepth 12000 in\nset_option maxHeartbeats 0 in\ntheorem almost : cover.length = 14 ∧ (∀ i j : Fin 21, ((matrix.getD i.val 0).testBit j.val = false ∧ ¬ ('+hole+')) ↔ (∃ k : Fin cover.length, i ∈ (cover.get k).1 ∧ j ∈ (cover.get k).2)) := by decide +kernel\nend '+name+'\n'
 (d/'Almost.lean').write_text(w)
