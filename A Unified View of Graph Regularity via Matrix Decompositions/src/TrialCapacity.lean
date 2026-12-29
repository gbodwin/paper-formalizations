import TrialBuilder
import TrialFast
namespace GraphRegularity.Gate.Trial.Unary
open Machine Addr Cost LearnRun
def size (n b : Plan) := n*(b+1)+b
def minor (n b : Plan) := n*(n+(n*n+1)*b)
def det (n b : Plan) := minor n b+minor n b
def form (n b c d : Plan) := n*(c+(d+d+(d+d)+1)+1)+n*n*(b+d+d+1)+1
def twice (n b c d : Plan) := form n b c d+form n b c d+1
def keep (n b : Plan) := det (2*n) (twice n b b 0)
def output (n b d : Plan) := d+(form n b b d+0+1+twice n b b d+d)+1
def test (n b : Plan) := output n (size 4 b) (keep n (size 4 b))
def stage (n b : Plan) := size 4 b+test n b
def capacity (n b : Plan) := stage n b+keep n (stage n b)
def prec (n b : Plan) := size (4*(n*5+n*(n*3+1)+1)+6) b+1
variable (n b c d : Plan) (a : Params)
theorem sizeV : (size n b).value a = Expr.width (n.value a) (b.value a) := rfl
theorem minorV : (minor n b).value a = minorBits (n.value a) (b.value a) := rfl
theorem detV : (det n b).value a = Cost.width (n.value a) (b.value a) := rfl
theorem formV : (form n b c d).value a = bilinear (n.value a) (b.value a) (c.value a) (d.value a) := rfl
theorem twiceV : (twice n b c d).value a = polar (n.value a) (b.value a) (c.value a) (d.value a) := rfl
theorem keepV : (keep n b).value a = stored (n.value a) (b.value a) (b.value a) := by
  rw [keep,detV,twiceV];rfl
theorem outputV : (output n b d).value a =
    outSize (n.value a) (b.value a) (b.value a) (d.value a) := by
  simp only [output,addValue,formV,twiceV];rfl
theorem testV : (test n b).value a = WL.testBits (n.value a) (b.value a) := by
  rw [test,outputV,keepV,sizeV];rfl
theorem stageV : (stage n b).value a = Pass.level (n.value a) (b.value a) := by
  rw [stage,addValue,sizeV,testV];rfl
theorem capacityV : (capacity n b).value a = Pass.capacity (n.value a) (b.value a) := by
  rw [capacity,addValue,keepV,stageV];rfl
theorem precV : (prec n b).value a = precision (n.value a) (b.value a) := by
  rw [prec,addValue,sizeV];rfl
end GraphRegularity.Gate.Trial.Unary
