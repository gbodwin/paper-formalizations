import InitLocal
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b e K F D Q : ℕ}

/-- Classification, exactly one guard for each small center, and the printed
bottleneck inequality, in addition to all completion invariants. -/
def Classified (I : Initial G H a b D e K F Q (b^2*e)) (test : ℕ → ℕ → Prop) : Prop :=
  ∃ (S : Finset V) (s : V → ℕ),
    (∀ x, ∃ v ∈ S, x ∈ ball G v (I.R v)) ∧
    (∑ v ∈ S, (ball G v (2*I.R v)).card) ≤ 4^a*Fintype.card V ∧
    (∀ v ∈ S, b^3 ≤ I.R v ∧ I.R v ≤ 2*(b^3*D)) ∧
    (∀ v, v ∈ I.C ↔ v ∈ S ∧ test (I.R v) (ball G v (2*I.R v)).card) ∧
    (∀ v t, (v,t) ∈ I.B ↔ v ∈ S ∧ v ∉ I.C ∧ t = s v) ∧
    ∀ v t, (v,t) ∈ I.B → I.R v < t ∧ t ≤ 2*I.R v ∧
      (layer G v t).card^4 ≤ (ball G v t).card*e^3

theorem classified_cover (G : SimpleGraph V) (ha : 0 < a)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D)
    (inner : Promoted.{u} (Fintype.card V) K F b e)
    (test : ℕ → ℕ → Prop) (scale : guardScale b e ≤ Q)
    (vol : ∀ r m, b^3 ≤ r → test r m → b^3*Q ≤ 64*m)
    (choice : ∀ v r, b^3 ≤ r → r ≤ 2*(b^3*D) →
      ¬ test r (ball G v (2*r)).card → GuardChoice G v r e K) :
    ∃ H : SimpleGraph V, ∃ I : Initial G H a b D e K F Q (b^2*e), Classified I test := by
  classical
  obtain ⟨S,R,rad,cover,mass⟩ := lemma_thirteen G (b^3) a ha
  have radii (v) (hv : v ∈ S) : b^3 ≤ R v ∧ R v ≤ 2*(b^3*D) := by
    obtain ⟨d,hd,dt,r⟩ := rad v hv
    rw [r]
    exact ⟨(Nat.le_mul_of_pos_right _ hd).trans (by omega),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dil d dt))⟩
  let big := fun v => test (R v) (ball G v (2*R v)).card
  have ex (v : V) : ∃ J s d, v ∈ S → Equipped G J v b e K F (R v) s d (big v) := by
    by_cases hv : v ∈ S
    · obtain ⟨lo,hi⟩ := radii v hv
      obtain ⟨J,s,d,h⟩ := equip_cluster G v (R v) (big v) inner
        (fun h => (Nat.mul_le_mul_left _ scale).trans (vol _ _ lo h)) (choice v _ lo hi)
      exact ⟨J,s,d,fun _ => h⟩
    exact ⟨G,0,0,fun h => (hv h).elim⟩
  choose J s err hJ using ex
  let H := ⨆ v ∈ S, J v
  let C := S.filter big
  let B : Set (V × ℕ) := {p | p.1 ∈ S ∧ p.1 ∉ C ∧ p.2 = s p.1}
  have le (v) (hv : v ∈ S) : J v ≤ H := le_iSup₂_of_le v hv le_rfl
  have good (v) (hv : v ∈ C) :=
    (hJ v (mem_filter.mp hv).1).2.2.1 (mem_filter.mp hv).2
  have small (v) (t : ℕ) (h : (v,t) ∈ B) : R v < t ∧ t ≤ 2*R v ∧
      (layer G v t).card^4 ≤ (ball G v t).card*e^3 ∧ Short G (J v) v t (R v) ∧
      LayerExact G (J v) v t := by
    rw [show t = s v from h.2.2]
    exact (hJ v h.1).2.2.2 (fun z => h.2.1 (mem_filter.mpr ⟨h.1,z⟩))
  have cheap (v) (hv : v ∈ S) (t) (sh : Short G (J v) v t (R v))
      (x) (hx : x ∈ ball G v t) (y) (hy : y ∈ ball G v t) :
      H.edist x y ≤ ↑(8*(b^3*D) : ℕ) := by
    have upper := (radii v hv).2
    exact (SimpleGraph.edist_anti (le v hv)).trans ((sh x hx y hy).trans
      (ENat.natCast_le_natCast.mpr (by omega)))
  refine ⟨H,⟨C,B,R,err,iSup₂_le (fun v hv => (hJ v hv).1),?_,?_,
    fun v hv => radii v (mem_filter.mp hv).1,
    fun v hv => vol _ _ (radii v (mem_filter.mp hv).1).1 (mem_filter.mp hv).2,?_,?_,
    fun v t h => cheap v h.1 t (small v t h).2.2.2.1,
    fun v hv => cheap v (mem_filter.mp hv).1 _ (good v hv).1,?_,
    fun v hv => (good v hv).2.2⟩,S,s,cover,mass,radii,fun _ => mem_filter,
    fun _ _ => Iff.rfl,fun v t h => ⟨(small v t h).1,(small v t h).2.1,(small v t h).2.2.1⟩⟩
  · apply (union_bound S J).trans
    apply le_trans _ (Nat.mul_le_mul_left _ mass)
    rw [mul_sum]
    exact sum_le_sum (fun v hv => (hJ v hv).2.1)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans mass
  · intro x
    obtain ⟨v,hv,hx⟩ := cover x
    by_cases h : v ∈ C
    · exact Or.inl ⟨v,h,hx⟩
    right
    intro free
    have z : (v,s v) ∈ B := ⟨hv,h,rfl⟩
    exact free v (s v) z ((in_ball.mp hx).trans_lt (ENat.natCast_lt_natCast.mpr (small v _ z).1))
  · intro v t h u w hu hw
    exact (SimpleGraph.edist_anti (le v h.1)).trans ((small v t h).2.2.2.2 u w hu hw)
  · intro v hv x y
    exact (SimpleGraph.edist_anti (le v (mem_filter.mp hv).1)).trans ((good v hv).2.1 x y)

end Better.Balls
