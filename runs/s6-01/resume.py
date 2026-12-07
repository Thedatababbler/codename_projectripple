"""S6 supervisor with the post-arm-only reader for the documented B certificate audit fix."""
from pathlib import Path
import ast,inspect,sys,json
root=Path(__file__).resolve().parents[2];sys.path.insert(0,str(root/'tools'))
from s6 import gate
from s6_run import main
def install_offline_audit_fix():
    tree=ast.parse(inspect.getsource(gate.replay))
    matches=[n for n in ast.walk(tree) if isinstance(n,ast.ImportFrom) and n.module=='collections' and [a.name for a in n.names]==['Counter']]
    assert len(matches)==1 and gate.Counter is __import__('collections').Counter
    class RemoveLocalImport(ast.NodeTransformer):
        def visit_ImportFrom(self,node):
            return None if node is matches[0] else node
    code=compile(RemoveLocalImport().visit(tree),gate.__file__+':offline-counter-scope','exec')
    exec(code,vars(gate))
if __name__=='__main__':
    install_offline_audit_fix()
    main()
