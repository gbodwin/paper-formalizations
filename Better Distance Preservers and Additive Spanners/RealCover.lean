import RealGrowth
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {E : ℝ} {a b e K F D Q Z : ℕ}

def EquippedReal (E : ℝ) (G H : SimpleGraph V) (v : V) (e K F Z r s d : ℕ) (big : Prop) :=
  H ≤ G ∧ H.edgeSet.ncard ≤ (1+K*e)*(ball G v (2*r)).card ∧
    (big → Short G H v (2*r) r ∧ Local G H (ball G v (2*r)) d ∧
      d*Z ≤ 8*F*(ball G v (2*r)).card) ∧
    (¬ big → r < s ∧ s ≤ 2*r ∧ ThinAt E G v s ∧
      Short G H v s r ∧ LayerExact G H v s)

def ClassifiedReal (E : ℝ) (I : Initial G H a b D e K F Q (b^2*e)) (test : ℕ → ℕ → Prop) : Prop :=
  ∃ (S : Finset V) (s : V → ℕ),
    (∀ x, ∃ v ∈ S, x ∈ ball G v (I.R v)) ∧
    (∑ v ∈ S, (ball G v (2*I.R v)).card) ≤ 4^a*Fintype.card V ∧
    (∀ v ∈ S, b^3 ≤ I.R v ∧ I.R v ≤ 2*(b^3*D)) ∧
    (∀ v, v ∈ I.C ↔ v ∈ S ∧ test (I.R v) (ball G v (2*I.R v)).card) ∧
    (∀ v t, (v,t) ∈ I.B ↔ v ∈ S ∧ v ∉ I.C ∧ t = s v) ∧
    ∀ v t, (v,t) ∈ I.B → I.R v < t ∧ t ≤ 2*I.R v ∧
      ThinAt E G v t
def GuardReal (E : ℝ) (G : SimpleGraph V) (v : V) (r e K : ℕ) :=
  ∃ s, r < s ∧ s ≤ 2*r ∧ ThinAt E G v s ∧ Boundary G v s e K

theorem equip_real (G : SimpleGraph V) (v : V) (r : ℕ) (big : Prop)
    (inner : AtVolume.{u} (Fintype.card V) K F Q e b Z)
    (vol : big → b^3*Q ≤ 64*(ball G v (2*r)).card)
    (choice : ¬ big → GuardReal E G v r e K) :
    ∃ H s d, EquippedReal E G H v e K F Z r s d big := by
  classical
  by_cases h : big
  · let S := ball G v (2*r)
    obtain ⟨J,d,⟨sub,jp⟩,jc,je⟩ := inner (W := ↥S) (G.induce (S : Set V))
      (by rw [Fintype.card_coe]; exact card_le_univ _) (by rw [Fintype.card_coe]; exact vol h)
    obtain ⟨L,le,cost,dist⟩ := lift_graph G S sub
    rw [Fintype.card_coe] at jc je
    obtain ⟨H,inc,subH,sz,short⟩ := attach_tree G v (le_refl (2*r)) L le (cost.trans jc)
    exact ⟨H,0,d,subH,sz,fun _ => ⟨short,fun x y =>
      (SimpleGraph.edist_anti inc).trans ((dist x y).trans (jp x y)),je⟩,fun nh => (nh h).elim⟩
  obtain ⟨s,rs,sr,thin,J,sub,jc,jp⟩ := choice h
  obtain ⟨L,le,cost,dist⟩ := lift_graph G (ball G v s) sub
  obtain ⟨H,inc,subH,sz,short⟩ := attach_tree G v sr L le (cost.trans jc)
  exact ⟨H,s,0,subH,sz,fun yes => (h yes).elim,fun _ => ⟨rs,sr,thin,short,
    fun x y hx hy => (SimpleGraph.edist_anti inc).trans ((dist x y).trans (jp x y hx hy).le)⟩⟩

theorem cover_real (G : SimpleGraph V) (hz : b^2*e ≤ Z) (ha : 0 < a)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D)
    (inner : AtVolume.{u} (Fintype.card V) K F Q e b Z)
    (test : ℕ → ℕ → Prop)
    (vol : ∀ r m, b^3 ≤ r → test r m → b^3*Q ≤ 64*m)
    (choice : ∀ v r, b^3 ≤ r → r ≤ 2*(b^3*D) →
      ¬ test r (ball G v (2*r)).card → GuardReal E G v r e K) :
    ∃ H : SimpleGraph V, ∃ I : Initial G H a b D e K F Q Z, ClassifiedReal E (I.padded hz) test := by
  classical
  obtain ⟨S,R,rad,cover,mass⟩ := lemma_thirteen G (b^3) a ha
  have radii (v) (hv : v ∈ S) : b^3 ≤ R v ∧ R v ≤ 2*(b^3*D) := by
    obtain ⟨d,hd,dt,r⟩ := rad v hv
    rw [r]
    exact ⟨(Nat.le_mul_of_pos_right _ hd).trans (by omega),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dil d dt))⟩
  let big := fun v => test (R v) (ball G v (2*R v)).card
  have ex (v : V) : ∃ J s d, v ∈ S → EquippedReal E G J v e K F Z (R v) s d (big v) := by
    by_cases hv : v ∈ S
    · obtain ⟨lo,hi⟩ := radii v hv
      obtain ⟨J,s,d,h⟩ := equip_real G v (R v) (big v) inner
        (vol _ _ lo) (choice v _ lo hi)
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
      ThinAt E G v t ∧ Short G (J v) v t (R v) ∧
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
