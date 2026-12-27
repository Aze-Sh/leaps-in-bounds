"""Build locally, compare the theorem to the pinned statement and check its axiom dependencies."""
from pathlib import Path
import argparse,json,os,subprocess,sys
root=Path(__file__).resolve().parent
os.chdir(root)
p=argparse.ArgumentParser()
p.add_argument('order',type=int,nargs='*')
p.add_argument('--resume',action='store_true')
p.add_argument('--full',action='store_true',help='add a second, declaration-by-declaration Lean kernel replay')
args=p.parse_args()
meta=json.loads(Path('proofs.json').read_text(encoding='utf8'))
orders=args.order or list(map(int,meta['theorems']))
for n in orders:
 if str(n) not in meta['theorems']:sys.exit('Order not supplied.')
flags=['--resume'] if args.resume else []
subprocess.run([sys.executable,'replay.py',*flags,*map(str,orders)],check=True)
dest=root/'build'
os.environ['LEAN_PATH']=str(dest)+os.pathsep+os.environ.get('LEAN_PATH','')
rel=Path('LeapsInBounds/Statements/Zarankiewicz')
trusted=(dest/rel).with_suffix('.olean')
trusted.parent.mkdir(parents=True,exist_ok=True)
subprocess.run(['lean','-j1','-s131072','-o',str(trusted),str(rel.with_suffix('.lean'))],check=True)
for n in orders:
 target=meta['theorems'][str(n)]
 k,key=target['upper'],target['name']
 ordered=Path('order'+str(n)+'.txt')
 listed=ordered.read_text(encoding='utf8').split()
 closure=[]
 def add(m):
  if m in closure:return
  for b in meta['imports'][m]:add(b)
  closure.append(m)
 add(target['module'])
 if listed!=closure:sys.exit('Incorrect dependency order for '+str(n))
 for extra in ([['quick'],[]]if args.full else [['quick']]):
  cmd=['lean','-j1','-s131072','--run','CheckBound.lean',str(n),str(k),key,str(ordered),*extra]
  print(' '.join(cmd),flush=True)
  subprocess.run(cmd,check=True)
print('All requested checks passed.')
