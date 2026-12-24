import sys, os
sys.path.insert(0, "/ratnes/tests")
os.chdir("/ratnes/tests")
import importlib
mod = importlib.import_module(sys.argv[1])
cls = getattr(mod, sys.argv[2])
ids = [c.id for c in cls("check").cases()] if False else [c.id for c in cls.__new__(cls).cases()]
passed = set(open("/work/results/%s.txt" % sys.argv[3]).read().split())
fails = sorted(i for i in ids if i not in passed)
open("/work/results/%s.fail" % sys.argv[3], "w").write("\n".join(fails) + "\n")
print(len(ids), len(passed), len(fails))
