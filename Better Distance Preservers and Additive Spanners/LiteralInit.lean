import Allocations
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a K L b e D : ℕ} {β E : ℝ}

def reserve (b e : ℕ) : ℕ := 128*(b^2*e)

abbrev ReadyAt (G H : SimpleGraph V) (a b D e U : ℕ) :=
  Initial G H a b (8*D) e U 512 (b*e) (reserve b e)

def Implements (A : Allocation G β E a) {H : SimpleGraph V} {U : ℕ}
    (I : ReadyAt G H a b D e U) :=
  I.C = A.C ∧ I.B = A.B ∧ I.R = A.R ∧
    (∀ v ∈ I.C, (I.err v:ℝ)^2*E ≤ 16*(ball G v (2*I.R v)).card) ∧
    ∃ J : V → SimpleGraph V, H = ⨆ v ∈ A.S, J v ∧
      ∀ v ∈ A.S, Installed A v (J v) e U (I.err v)

theorem Allocation.prepare (A : Allocation G β E a) (conj : Conjecture.{u} K)
    (inner : Internal.{u} (Fintype.card V) L 4 e)
    (bp : 1 ≤ β) (he : 1 ≤ E) (lo : (b:ℝ)^3 ≤ β) (hi : β ≤ (2*(b:ℝ))^3)
    (le : E ≤ (e:ℝ)) (up : (e:ℝ) ≤ 2*E)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D) :
    ∃ (H : SimpleGraph V) (I : ReadyAt G H a b D e (2*K+internalK 1+L)), Implements A I := by
  classical
  obtain ⟨sizes,cover,mass,_⟩ := A.cover.spec bp dil
  have rad (v : V) : b^3 ≤ A.R v ∧ A.R v ≤ 2*(b^3*(8*D)) := by
    constructor
    · exact_mod_cast lo.trans (sizes v).1
    have h := (sizes v).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _))
    exact_mod_cast h.trans (le_of_eq (show 2*(2*(b:ℝ))^3*D = 2*((b:ℝ)^3*(8*D)) by ring))
  have vol (v) (hv : v ∈ A.C) := real_volume (rad v).1 (A.big v hv) up
  have ex (v : V) : ∃ J d, v ∈ A.S → Installed A v J e (2*K+internalK 1+L) d := by
    by_cases h : v ∈ A.S
    · obtain ⟨J,d,p⟩ := A.equip conj inner he le v h
      exact ⟨J,d,fun _ => p⟩
    exact ⟨G,0,fun hv => (h hv).elim⟩
  choose J d good using ex
  let H := ⨆ v ∈ A.S, J v
  have inc (v) (hv : v ∈ A.S) : J v ≤ H := le_iSup₂_of_le v hv le_rfl
  have big (v) (hv : v ∈ A.C) := (good v (A.sub hv)).2.2.1 hv
  have guard (v t) (h : (v,t) ∈ A.B) :
      Short G (J v) v t (A.R v) ∧ LayerExact G (J v) v t := by
    rw [show t = A.s v from h.2.2]
    exact (good v h.1).2.2.2 h.2.1
  have cheap (v) (hv : v ∈ A.S) (t) (sh : Short G (J v) v t (A.R v))
      (x) (hx : x ∈ ball G v t) (y) (hy : y ∈ ball G v t) :
      H.edist x y ≤ ↑(8*(b^3*(8*D)) : ℕ) :=
    (SimpleGraph.edist_anti (inc v hv)).trans ((sh x hx y hy).trans
      (ENat.natCast_le_natCast.mpr (by have := (rad v).2;omega)))
  refine ⟨H,⟨A.C,A.B,A.R,d,iSup₂_le (fun v hv => (good v hv).1),?_,?_,
    fun v _ => rad v,vol,?_,?_,fun v t h => cheap v h.1 t (guard v t h).1,
    fun v hv => cheap v (A.sub hv) _ (big v hv).1,?_,?_⟩,rfl,rfl,rfl,?_,J,rfl,good⟩
  · apply (union_bound A.S J).trans
    apply le_trans _ (Nat.mul_le_mul_left _ mass)
    rw [mul_sum]
    exact sum_le_sum (fun v hv => (good v hv).2.1)
  · exact (sum_le_sum_of_subset_of_nonneg A.sub (fun _ _ _ => Nat.zero_le _)).trans mass
  · intro x
    obtain ⟨v,hv,hx⟩ := cover x
    by_cases h : v ∈ A.C
    · exact Or.inl ⟨v,h,hx⟩
    exact Or.inr fun free => free v (A.s v) ⟨hv,h,rfl⟩
      ((in_ball.mp hx).trans_lt (ENat.natCast_lt_natCast.mpr (A.guard v hv h).1))
  · intro v t h u w hu hw
    exact (SimpleGraph.edist_anti (inc v h.1)).trans ((guard v t h).2 u w hu hw)
  · intro v hv x y
    exact (SimpleGraph.edist_anti (inc v (A.sub hv))).trans ((big v hv).2.1 x y)
  · intro v hv
    have z := scale_error (Z := b^2*e) (by ring_nf;exact le_rfl) (vol v hv) (big v hv).2.2
    unfold reserve
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 128 z).trans (by ring_nf;exact le_rfl)
  · intro v hv
    change (d v:ℝ)^2*E ≤ 16*(ball G v (2*A.R v)).card
    apply (mul_le_mul_of_nonneg_left le (sq_nonneg (d v:ℝ))).trans
    exact_mod_cast (big v hv).2.2
end Better.Balls
