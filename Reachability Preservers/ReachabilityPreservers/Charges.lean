import ReachabilityPreservers.FlowReady
namespace ReachabilityPreservers.Network
open Finset Run Cert
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def coef (z : Run.Trace (Tag V)) (t : Tag V) := z fun j => if j = t then 1 else 0

theorem expand {z : Run.Trace (Tag V)} (h : Lin (labels G Q d) z) (x : Table V) :
    z (fun t => constraint G Q d t x) =
    coef z .half * total Q x + (∑ p ∈ Q, coef z (.unit p)*upper p x) +
    (∑ k ∈ Q ×ˢ arcs G, coef z (.cost k)*budget G d k x) +
    (∑ k ∈ nodes Q d, coef z (.supply k)*balance G d k x) -
    (∑ k ∈ nodes Q d, coef z (.demand k)*balance G d k x) := by
  induction h with
  | zero => simp [coef]
  | atom t m =>
    cases t with
    | half => simp [coef,constraint]
    | unit p =>
      have u : p ∈ Q := by simpa [labels] using m
      simp [coef,constraint,ite_mul,u]
    | cost k =>
      have u : k ∈ Q ×ˢ arcs G := by simpa [labels] using m
      simp [coef,constraint,ite_mul,u]
    | supply k =>
      have u : k ∈ nodes Q d := by simpa [labels] using m
      simp [coef,constraint,ite_mul,u]
    | demand k =>
      have u : k ∈ nodes Q d := by simpa [labels] using m
      simp [coef,constraint,ite_mul,u]
  | plus _ _ i j =>
    dsimp only
    rw [i,j]
    simp only [coef,add_mul,sum_add_distrib]
    ring
  | scale c _ _ i =>
    dsimp only
    rw [i]
    simp only [coef,mul_assoc,← mul_sum]
    ring

theorem charges {z : Run.Trace (Tag V)} (h : Lin (labels G Q d) z) (x : Table V) :
    z (fun t => constraint G Q d t x) = -(price G z).amount Q +
      ∑ p ∈ Q, account G d (price G z) x p := by
  let D := price G z
  have q : (∑ k ∈ nodes Q d, coef z (.supply k)*balance G d k x) -
      (∑ k ∈ nodes Q d, coef z (.demand k)*balance G d k x) =
      ∑ p ∈ Q, ∑ i ∈ range (d+1), ∑ u, D.pot p i u * balance G d (p,i,u) x := by
    rw [← sum_sub_distrib,nodes,sum_product]
    apply sum_congr rfl
    intro p _
    rw [sum_product]
    exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => (sub_mul _ _ _).symm
  have pe : (∑ k ∈ Q ×ˢ arcs G, coef z (.cost k)*budget G d k x) =
      ∑ p ∈ Q, ∑ e ∈ arcs G, D.price p e * budget G d (p,e) x := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => sum_congr rfl fun e m => by simp [D,price,m,coef]
  rw [expand h,add_sub_assoc,q,pe]
  simp only [account,Dual.amount,total,upper,sum_add_distrib,sub_mul,mul_sub,sum_sub_distrib,
    mul_one,← mul_sum]
  simp only [D,price,coef]
  ring
end ReachabilityPreservers.Network
