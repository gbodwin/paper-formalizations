import TrialCapacity
namespace GraphRegularity.Gate.Trial.Unary
open Machine Addr Cost LearnRun
def sq (z : Plan) := z*z
def play (n k : Plan) := k+n*(k+1)+n
def inner (n j : Plan) := n*sq (4*n*j+1)+1
def learn (n j : Plan) := n+j+4*n*j+play n (inner n j*(4*n*j))
def reading (n b : Plan) := size (n*(n+1)) b
def price (n b j : Plan) :=
  (reading n (size 7 b)+b)+(reading n (b+b)+(b+b))+size 7 b+size 5 (learn n j)+b+j
def slate (n k : Plan) := n+(k+4)+sq n*(k+4+1)+play n ((n*sq (n+1)+1)*n)
def tolerance (n k j : Plan) := size (n*(n+1)+6) (k+j+4)
def plan (n k j : Plan) := prec n (capacity n (learn n (8*j)+price n (slate n k) (8*j)))
variable (n k j : Plan) (a : Params)
theorem sqV : (sq n).value a=(n.value a)^2 := by rw [sq,mulValue,pow_two]
theorem playV : (play n k).value a=WL.playBits (n.value a) (k.value a) := rfl
theorem innerV : (inner n j).value a=innerBudget (n.value a) (j.value a) := by
  rw [inner,addValue,mulValue,sqV];rfl
theorem learnV : (learn n j).value a=learnBits (n.value a) (j.value a) := by
  rw [learn,addValue,playV,mulValue (inner n j),innerV];rfl
theorem readingV : (reading n k).value a=WL.readWidth (n.value a) (k.value a) := rfl
theorem priceV : (price n k j).value a=Trial.budget (n.value a) (k.value a) (j.value a) := by
  simp only [price,addValue,readingV,sizeV,learnV];rfl
theorem slateV : (slate n k).value a=WL.slate (n.value a) (k.value a) := by
  simp only [slate,addValue,mulValue,sqV,playV];rfl
theorem toleranceV : (tolerance n k j).value a=toleranceBits (n.value a) (k.value a) (j.value a) := rfl
theorem planV : (plan n k j).value a=wd (n.value a) (k.value a) (j.value a) := by
  rw [plan,precV,capacityV,addValue,learnV,priceV,slateV];rfl
def standard := plan dim bound factor
def quick := plan dim (tolerance dim bound factor) factor
theorem standardV (n k j : ℕ) : standard.value (n,k,j)=wd n k j := by rw [standard,planV];rfl
theorem quickV (n k j : ℕ) : quick.value (n,k,j)=wd n (toleranceBits n k j) j := by
  rw [quick,planV,toleranceV];rfl
end GraphRegularity.Gate.Trial.Unary
