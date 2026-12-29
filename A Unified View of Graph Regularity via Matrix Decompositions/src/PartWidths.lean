import PartRates3
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Size
open Unary
def level (n b : Plan) := Unary.size (n*(n+1)+n+6) (b+4)+n
def edge (n : Plan) := 1+(n*(n+1)+n*(n*2+1)+1)+1+1
def node (n b : Plan) := Unary.size (n+1) (level n b)
def read (n b : Plan) := Unary.size (n*(n+1)) (Unary.size (edge n) (node n b))
def width (n b : Plan) := Unary.size (edge n) (Unary.size (n*n) (read n b))+1
def plan := width dim Unary.bound
def header := Unary.size 2 Unary.bound+1
theorem mainEq (n b : ℕ) : plan.value (n,b,0) = Calib.width n b := rfl
theorem headEq (n b : ℕ) : header.value (n,b,0) = Depth.width b := rfl
open Growth
variable {x y : Plan}
theorem levelG (a : Good x) (c : Good y) : Good (level x y) :=
  plus (sizeG (plus (plus (times a (plus a (num 1))) a) (num 6)) (plus c (num 4))) a
theorem edgeG (a : Good x) : Good (edge x) :=
  plus (plus (plus (num 1) (plus (plus (times a (plus a (num 1)))
    (times a (plus (times a (num 2)) (num 1)))) (num 1))) (num 1)) (num 1)
theorem readG (a : Good x) (c : Good y) : Good (read x y) :=
  sizeG (times a (plus a (num 1))) (sizeG (edgeG a) (sizeG (plus a (num 1)) (levelG a c)))
theorem planG : Good plan :=
  plus (sizeG (edgeG goodDim) (sizeG (times goodDim goodDim) (readG goodDim goodBound))) (num 1)
theorem headG : Good header := plus (sizeG (num 2) goodBound) (num 1)
end Size
end GraphRegularity.Gate.Trial.Partition
