import Outer.Growth
namespace Directed.Outer
open Ram
namespace Poly
variable {f g : Data → ℕ}
theorem clock (u : Poly f) (v : Poly g) :
    Poly (fun x => total (f x) x.C (g x)) := by
  have q : Poly Data.C := one (by intro x; unfold length; omega)
  unfold total base slope cellFee
  repeat' first | exact u | exact v | exact q | apply num | apply add | apply mul

theorem serviceTime (u : Poly f) (a d : ℕ) : Poly (fun x => setup (f x) x.B a d) := by
  have q : Poly Data.B := one (by intro x; unfold length; omega)
  unfold setup
  apply add (prep u)
  unfold service input encodeSize rowsMax colsMax
  repeat' first | exact u | exact q | apply num | apply add | apply mul | apply pow

theorem tape (u : Poly f) : Poly (fun x => Serial.tapeBound (f x) x.C) := by
  have q : Poly Data.C := one (by intro x; unfold length; omega)
  unfold Serial.tapeBound
  repeat' first | exact u | exact q | apply num | apply add | apply mul

theorem chain (u : Poly f) : Poly (fun x => chainFee (f x)) := by
  unfold chainFee serialStep squareFee cellFee lookup layer indexFee selectFee sweep
  repeat' first | exact u | apply num | apply add | apply mul

theorem clone (u : Poly f) : Poly (fun x => cloneFee (f x)) := by
  unfold cloneFee
  apply add _ (chain u)
  unfold cloneCost distFee layerFee squareFee cellFee layer indexFee selectFee sweep lookup
  repeat' first | exact u | apply num | apply add | apply mul

theorem node (u : Poly f) : Poly (fun x => vertexFee (f x)) := by
  unfold vertexFee scaleFee
  have v := clone u
  unfold cutStep squareFee cellFee layer indexFee selectFee sweep lookup
  repeat' first | exact u | exact v | apply num | apply add | apply mul

theorem arcs (u : Poly f) : Poly (fun x => edgeFee (f x)) := by
  unfold edgeFee
  apply add _ (node u)
  unfold portCost squareFee arcFee bucketFee layer indexFee sweep lookup
  repeat' first | exact u | apply num | apply add | apply mul

theorem vertexOrder : Poly (fun x => room x.n 0) := by
  have u : Poly Data.n := one (by intro x; unfold length; omega)
  unfold room Directed.budget
  repeat' first | exact u | apply num | apply add | apply mul
end Poly

theorem polynomial (a d : ℕ) :
    Poly (fun x => Serial.tapeBound (room x.n x.e) x.C) ∧
    Poly (fun x => total (room x.n 0) x.C (vertexFee (room x.n 0))) ∧
    Poly (fun x => total (room x.n x.e) x.C (edgeFee (room x.n x.e))) ∧
    Poly (fun x => full (room x.n 0) x.B a d x.C (vertexFee (room x.n 0))) ∧
    Poly (fun x => full (room x.n x.e) x.B a d x.C (edgeFee (room x.n x.e))) := by
  have v := Poly.clock Poly.vertexOrder (Poly.node Poly.vertexOrder)
  have e := Poly.clock Poly.order (Poly.arcs Poly.order)
  exact ⟨Poly.tape Poly.order,v,e,(Poly.serviceTime Poly.vertexOrder a d).add v,
    (Poly.serviceTime Poly.order a d).add e⟩
end Directed.Outer
