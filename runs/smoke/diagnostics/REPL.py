from lean_interact import Command, LeanREPLConfig, LeanServer
from lean_interact.project import LocalProject

config = LeanREPLConfig(project=LocalProject(directory="lean", auto_build=False))
with LeanServer(config) as server:
    print(server.run(Command(cmd="example : 1 + 1 = 2 := rfl")))
