import WeightedAdditive.NearFailure
import WeightedAdditive.TailFailure
import WeightedAdditive.LongFailure
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

/-- Count purchases in an arbitrary legal execution, including every initial segment. -/
inductive History (G : Graph V) (S : Finset V) (F : Ed V) : Ed V → ℕ → Prop
  | start : History G S F F 0
  | buy {H A : Ed V} {Z : Finset V} {t i : ℕ} {x y : V}
      (old : History G S F H t) (hx : x ∈ S) (hy : y ∈ S)
      (bad : ¬Can G H x y (dist G x y+4*G.W))
      (path : Path G H x y (dist G x y) i A Z) :
      History G S F (H ∪ A) (t+1)

variable [Fintype V] {S : Finset V} {t : ℕ}

theorem History.bounds (hist : History G S F H t) (hl : Light G F d) :
    Light G H d ∧ #F+t ≤ #H ∧
    #H*d + 3*#(marks G S F) ≤ #F*d + 3*#(marks G S H) := by
  induction hist with
  | start => exact ⟨hl,le_rfl,le_rfl⟩
  | @buy H A Z t i x y _ hx hy bad p ih =>
    obtain ⟨light,growth,cost⟩ := ih
    have ne : ¬ A ⊆ H := fun sub => bad ((p.use sub).weaken (by linarith [G.nonneg]))
    have strict : #H < #(H ∪ A) := card_lt_card ⟨subset_union_left,fun h =>
      ne (subset_union_right.trans h)⟩
    refine ⟨⟨union_subset light.1 p.sub,?_⟩,by omega,?_⟩
    · intro u v e en
      obtain ⟨R,hr,hR⟩ := light.2 u v e (fun he => en (mem_union_left _ he))
      exact ⟨R,hr,fun r hm => ⟨mem_union_left _ (hR r hm).1,(hR r hm).2⟩⟩
    have count := (Nat.mul_le_mul_right d p.cost).trans
      ((theorem5 light p (tight_dist G x y)).trans (Nat.mul_le_mul_left 3 (charge hx hy light.1 p bad)))
    have hmarks := card_sdiff_add_card_eq_card
      (marks_mono G S (subset_union_left (s₁ := H) (s₂ := A)))
    rw [union_cost,add_mul]
    omega

theorem History.terminal (hist : History G S F H t) (hl : Light G F d)
    (stop : ¬ ∃ x ∈ S, ∃ y ∈ S, Reach G x y ∧ ¬Can G H x y (dist G x y+4*G.W)) :
    Spans G H (S ×ˢ S) (4*G.W) := by
  refine ⟨(hist.bounds hl).1.1,?_⟩
  rintro ⟨x,y⟩ hp reach
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact Classical.byContradiction fun bad => stop ⟨x,hx,y,hy,reach,bad⟩

/-- Universal budget for any legal prefix. Counts of successful purchases and edges,
not an instruction count for a particular shortest-path implementation. -/
theorem History.budget (hist : History G S F H t) (hl : Light G F d)
    (hd : 0 < d) (sz : #F ≤ Fintype.card V*d) (hs : #S ≤ d^2) :
    t ≤ #G.E - #F ∧ #H ≤ 7*Fintype.card V*d ∧
      t*d ≤ 6*Fintype.card V*#S := by
  obtain ⟨light,growth,cost⟩ := hist.bounds hl
  have bound := card_le_card light.1
  have count : #(marks G S H) ≤ #S * (Fintype.card V * 2) := by
    apply (card_le_card (filter_subset ..)).trans
    simp
  have le : #H*d ≤ #F*d + 6*Fintype.card V*#S := by
    rw [show 6*Fintype.card V*#S = 3*(#S*(Fintype.card V*2)) by ring]
    omega
  refine ⟨by omega,Nat.le_of_mul_le_mul_right ?_ hd,?_⟩
  · apply le.trans
    apply (Nat.add_le_add (Nat.mul_le_mul_right d sz) (Nat.mul_le_mul_left _ hs)).trans
    apply le_of_eq
    ring
  have e := (Nat.mul_le_mul_right d growth).trans le
  rw [add_mul] at e
  omega

end WA
