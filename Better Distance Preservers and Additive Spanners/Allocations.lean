import SharpInner
import Selection
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a K L b e : ℕ} {β E : ℝ}

/-- Either label is permitted on overlaps. The selected boundary can be any
qualifying layer. No rounding of the classification density. -/
structure Allocation (G : SimpleGraph V) (β E : ℝ) (a : ℕ) where
  S : Finset V
  R : V → ℕ
  C : Finset V
  s : V → ℕ
  cover : LiteralCover G β a S R
  sub : C ⊆ S
  big : ∀ v ∈ C, LargeAt E (R v) (ball G v (2*R v)).card
  guard : ∀ v ∈ S, v ∉ C → R v < s v ∧ s v ≤ 2*R v ∧ ThinAt E G v (s v)

theorem allocation_exists (G : SimpleGraph V) (β : ℝ) (he : 1 ≤ E) (ha : 0 < a) :
    Nonempty (Allocation G β E a) := by
  classical
  obtain ⟨S,R,cov⟩ := literal_exists G β ha
  let C := S.filter fun v => LargeAt E (R v) (ball G v (2*R v)).card
  have ex (v : V) : ∃ t, v ∈ S → v ∉ C → R v < t ∧ t ≤ 2*R v ∧ ThinAt E G v t := by
    rcases real_fourteen G v (R v) (show 0 ≤ E by linarith) with hi|⟨t,good⟩
    · exact ⟨0,fun m n => (n (mem_filter.mpr ⟨m,hi⟩)).elim⟩
    exact ⟨t,fun _ _ => good⟩
  choose s hs using ex
  exact ⟨⟨S,R,C,s,cov,filter_subset _ _,fun _ h => (mem_filter.mp h).2,hs⟩⟩

def Allocation.B (A : Allocation G β E a) : Set (V × ℕ) :=
  {p | p.1 ∈ A.S ∧ p.1 ∉ A.C ∧ p.2 = A.s p.1}

def Installed (A : Allocation G β E a) (v : V) (J : SimpleGraph V) (e L d : ℕ) :=
  J ≤ G ∧ J.edgeSet.ncard ≤ (1+L*e)*(ball G v (2*A.R v)).card ∧
    (v ∈ A.C → Short G J v (2*A.R v) (A.R v) ∧ Local G J (ball G v (2*A.R v)) d ∧
      d^2*e ≤ 4^2*(ball G v (2*A.R v)).card) ∧
    (v ∉ A.C → Short G J v (A.s v) (A.R v) ∧ LayerExact G J v (A.s v))

theorem Allocation.equip (A : Allocation G β E a) (conj : Conjecture.{u} K)
    (inner : Internal.{u} (Fintype.card V) L 4 e)
    (he : 1 ≤ E) (le : E ≤ (e:ℝ)) (v : V) (hv : v ∈ A.S) :
    ∃ J d, Installed A v J e (2*K+internalK 1+L) d := by
  classical
  by_cases h : v ∈ A.C
  · let S := ball G v (2*A.R v)
    obtain ⟨J,d,⟨sub,jp⟩,jc,je⟩ := inner (W := ↥S) (G.induce (S : Set V))
      (by rw [Fintype.card_coe];exact card_le_univ _)
    obtain ⟨U,inc,cost,dist⟩ := lift_graph G S sub
    rw [Fintype.card_coe] at jc je
    obtain ⟨H,inj,subH,sz,short⟩ := attach_tree G v (le_refl (2*A.R v)) U inc (cost.trans jc)
    refine ⟨H,d,subH,sz.trans ?_,fun _ => ⟨short,fun x y =>
      (SimpleGraph.edist_anti inj).trans ((dist x y).trans (jp x y)),je⟩,fun nh => (nh h).elim⟩
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _)
  have ep : 0 < e := by exact_mod_cast he.trans le
  obtain ⟨_,sr,thin⟩ := A.guard v hv h
  have bd : Boundary G v (A.s v) e (2*K+internalK 1) := by
    apply printed_boundary conj ep
    exact_mod_cast LE.le.trans thin (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) le 3) (Nat.cast_nonneg _))
  obtain ⟨J,sub,jc,jp⟩ := bd
  obtain ⟨U,inc,cost,dist⟩ := lift_graph G (ball G v (A.s v)) sub
  obtain ⟨H,inj,subH,sz,short⟩ := attach_tree G v sr U inc (cost.trans jc)
  refine ⟨H,0,subH,sz.trans ?_,fun yes => (h yes).elim,fun _ => ⟨short,
    fun x y hx hy => (SimpleGraph.edist_anti inj).trans ((dist x y).trans (jp x y hx hy).le)⟩⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
end Better.Balls
