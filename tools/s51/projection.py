"""Recover discarded fields of a deterministic projected return inside the original restricted Python worker."""
import ast
from pathlib import Path
from tempfile import TemporaryDirectory
from s3.toolbox import worker,MASKS
from research_loop.store import encode

def expand(code):
    try:tree=ast.parse(code)
    except (ValueError,SyntaxError):return None
    names={n.name for n in tree.body if isinstance(n,ast.FunctionDef)}
    last=tree.body[-1] if tree.body else None
    if not isinstance(last,ast.Assign) or not any(isinstance(t,ast.Name) and t.id=='result' for t in last.targets):return None
    projected=[n for n in ast.walk(last.value) if isinstance(n,ast.Subscript) and isinstance(n.slice,ast.Constant) and n.slice.value==0 and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id in names]
    if len(projected)!=1:return None
    target=projected[0];parents={id(child):node for node in ast.walk(last.value) for child in ast.iter_child_nodes(node)}
    outer=parents.get(id(target));replace=outer if isinstance(outer,ast.Call) and isinstance(outer.func,ast.Name) and outer.func.id=='str' and outer.args==[target] else target
    class Expose(ast.NodeTransformer):
        def visit(self,node):
            if node is replace:return ast.Call(func=ast.Name(id='_save_projection',ctx=ast.Load()),args=[target.value],keywords=[])
            return super().visit(node)
    last.value=Expose().visit(last.value)
    pos=tree.body.index(last)
    tree.body[pos:pos]=ast.parse("def _save_projection(value):\n return {'_projected':str(value[0]),'_evidence':value[1:]}").body
    return ast.unparse(ast.fix_missing_locations(tree))

def recover(code,original):
    expanded=expand(code)
    if not expanded:return None
    with TemporaryDirectory() as td:
        z=worker(Path(td),dict(op='python',seed=MASKS,code=expanded))
    if z.get('status')!='ok':return dict(status='exploratory',diagnostic=z)
    full=z['result']
    def check(x,y):
        if isinstance(y,dict) and set(y)=={'_projected','_evidence'}:return str(x)==y['_projected']
        if isinstance(x,dict) and isinstance(y,dict):return x.keys()==y.keys() and all(check(x[k],y[k]) for k in x)
        if isinstance(x,list) and isinstance(y,list):return len(x)==len(y) and all(check(a,b) for a,b in zip(x,y))
        return x==y
    if not check(original,full):return dict(status='exploratory',reason='recomputed values differ')
    slices=[]
    if isinstance(full,dict):
        for minimum,layer in full.items():
            if not isinstance(layer,dict) or not str(minimum).isdigit():continue
            for key,rows in layer.items():
                if not str(key).isdigit() or not isinstance(rows,list):continue
                if all(isinstance(row,list) and len(row)==3 and isinstance(row[2],dict) and len(row[2].get('_evidence',[]))==1 for row in rows):
                    slices.append(dict(rule='pair_objective',minimum=int(minimum),overlap=int(key),prices=[[p,q,z['_evidence'][0]] for p,q,z in rows],original_values=[str(z['_projected']) for p,q,z in rows]))
    return dict(status='recovered',full=full,slices=slices)
