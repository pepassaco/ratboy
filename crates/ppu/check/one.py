import sys, os, time
sys.path.insert(0, "/ratnes/tests"); os.chdir("/ratnes/tests")
import test_gambatte, suite
cs = [c for c in test_gambatte.Gambatte.__new__(test_gambatte.Gambatte).cases() if sys.argv[1] in c.id]
for c in cs:
    t=time.time(); print(c.id, suite._attempt(c), round(time.time()-t,1))
