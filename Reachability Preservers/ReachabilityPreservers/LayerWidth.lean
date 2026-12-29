import ReachabilityPreservers.LayerClear
namespace ReachabilityPreservers.Network.Layer
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def Small (x : Rounding.LP V) (b : ℕ) : Prop :=
  x.scale ≤ 2^b ∧ (∀ e, x.cap e ≤ 2^b) ∧ (∀ q, x.value q ≤ 2^b) ∧
    (∀ q i e, x.flux q i e ≤ 2^b) ∧
    (∀ q i u, x.pos q i u ≤ 2^(b+Fintype.card V))

theorem fields {p : Record G Q d} {b : ℕ} (h : ∀ i, p i ≤ 2^b) : Small (result p) b := by
  have k (a : Var V) : number p a ≤ 2^b := by
    unfold number
    split
    · exact (Nat.sub_le _ _).trans (h _)
    exact Nat.zero_le _
  have f (q i e) : (result p).flux q i e ≤ 2^b := by
    unfold result construct
    dsimp only
    split
    · exact k _
    exact Nat.zero_le _
  refine ⟨h _,fun _ => k _,fun _ => k _,f,fun q i u => ?_⟩
  by_cases e : i=0
  · have a : (result p).pos q i u ≤ 2^b := by
      simp only [result,construct,e,↓reduceIte,Rounding.point]
      split
      · exact k _
      exact Nat.zero_le _
    exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have a : (result p).pos q i u = ∑ v, (result p).flux q (i-1) (v,u) := by
    simp only [result,construct,e,↓reduceIte]
  rw [a,pow_add]
  apply (sum_le_sum (s := univ) (fun v _ => f q (i-1) (v,u))).trans
  simpa [mul_comm] using Nat.mul_le_mul_right (2^b) (Nat.lt_two_pow_self (n := Fintype.card V)).le

theorem certificate {p : Record G Q d} (h : check G Q d p = true) :
    let w := bitsNeeded G Q d
    w ≤ Short.LP.poly (ceiling G Q d) ∧ Small (result p) w ∧
    (result p).Optimal G Q d ∧ (result p).cost G = p (some none) ∧
    (result p).scale = p none ∧ (result p).cost G ≤ 2^w ∧
    (∀ j, Run.Width w (Short.LP.dual (Short.LP.decode p) j)) ∧
    Run.Width w (Short.LP.cost p) := by
  obtain ⟨a,b,_⟩ := dimensions G Q d
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨m,e⟩ := optimum h.2
  refine ⟨(Short.LP.lengths a b).1,fields h.1,m,e,rfl,e.le.trans (h.1 _),?_⟩
  exact (Short.LP.widths (p := p) (of_decide_eq_true h.2).1 h.1).2

theorem sizes_checked (G Q : Graph V) (d : ℕ) :
    let P := ceiling G Q d
    let n := Fintype.card (Column G Q d)
    let m := Fintype.card (Index G Q d)
    Short.LP.inputBits n m P ≤ (P*P+P+P)*(P+2) ∧
    Short.LP.outputBits n m P ≤ (P+P+(P+P)+1+1)*(Short.LP.poly P+1) := by
  obtain ⟨a,b,_⟩ := dimensions G Q d
  exact (Short.LP.lengths a b).2

theorem arithmetic {p : Record G Q d} (h : check G Q d p = true)
    (j : Short.LP.Eqn (Column G Q d) (Index G Q d))
    (s : Finset (Short.LP.Col (Column G Q d) (Index G Q d))) :
    let P := ceiling G Q d
    (∑ i ∈ s, (matrix G Q d).system j i * p i).natAbs ≤ 2^(5*P+2+Short.LP.poly P) := by
  obtain ⟨a,b,k⟩ := dimensions G Q d
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Short.LP.partial_sums k a b h.1 j s

end ReachabilityPreservers.Network.Layer
