import OnlineReachabilityPreservers.MapleDebit

/-! An excluded support contains a saturated incidence or a member of the compressed family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

structure Rules (F : Finset (Finset V)) (tags : Finset V → Finset (Finset V)) (q b C : ℕ) : Prop where
  size : ∀ e ∈ F, q < e.card ∧ e.card ≤ b
  part : ∀ e ∈ F, ∀ s ∈ tags e, s ⊆ e ∧ q < s.card
  cost : ∀ e ∈ F, ∑ s ∈ tags e, s.card ≤ b*C
  pos : 0 < C

def hot (P : Finset (Finset V)) (U : Finset V) (D : ℕ) :=
  U.filter fun v => D ≤ (Larch.star P v).card

theorem heat (inside : ∀ e ∈ P, e ⊆ U) (size : ∀ e ∈ P, e.card ≤ b) :
    (hot P U D).card * D ≤ P.card*b := by
  rw [← smul_eq_mul,← sum_const]
  have up : (∑ e ∈ P, e.card) ≤ ∑ _e ∈ P, b := sum_le_sum size
  rw [sum_const,smul_eq_mul] at up
  apply le_trans _ ((degree_sum inside).le.trans up)
  exact (sum_le_sum (g := fun v => (Larch.star P v).card)
    (fun v m => (mem_filter.mp m).2)).trans (sum_le_sum_of_subset (filter_subset _ _))

theorem cover (inside : ∀ e ∈ F, e ⊆ U) (rule : Rules F tags q b C)
    (sub : P ⊆ F) (maxed : ∀ e ∈ F, e ∉ P → Blocked tags P D C e) :
    ∃ G : Finset (Finset V), (∀ s ∈ G, s ⊆ U ∧ q < s.card) ∧
      (∑ s ∈ G, s.card) ≤ P.card * b ∧ ∀ e ∈ F,
        (∃ x ∈ e, x ∈ hot P U D) ∨ ∃ s ∈ G, s ⊆ e := by
  let H := heavy tags P U C
  let G := H ∪ (P \ charged tags P H)
  have sat (s) (m : s ∈ H) : C ≤ (uses tags P s).card := (mem_filter.mp m).2
  refine ⟨G,?_,compress rule.pos (fun e me => (rule.size _ (sub me)).2)
    (fun e me => rule.cost _ (sub me)) sat,?_⟩
  · intro s ms
    rcases mem_union.mp ms with h|h
    · obtain ⟨e,on⟩ := card_pos.mp (rule.pos.trans_le (sat s h))
      obtain ⟨m,tag⟩ := mem_filter.mp on
      exact ⟨mem_powerset.mp (mem_filter.mp h).1,(rule.part e (sub m) s tag).2⟩
    have m := sub (mem_sdiff.mp h).1
    exact ⟨inside s m,(rule.size s m).1⟩
  intro e m
  by_cases picked : e ∈ P
  · right
    by_cases debit : e ∈ charged tags P H
    · obtain ⟨s,on⟩ := (mem_filter.mp debit).2
      exact ⟨s,mem_union_left _ (mem_inter.mp on).1,(rule.part e m s (mem_inter.mp on).2).1⟩
    exact ⟨e,mem_union_right _ (mem_sdiff.mpr ⟨picked,debit⟩),Subset.rfl⟩
  rcases maxed e m picked with ⟨x,hx,satx⟩|⟨s,tag,sats⟩
  · exact .inl ⟨x,hx,mem_filter.mpr ⟨inside e m hx,satx⟩⟩
  have part := (rule.part e m s tag).1
  exact .inr ⟨s,mem_union_left _ (mem_filter.mpr ⟨mem_powerset.mpr (part.trans (inside e m)),sats⟩),part⟩

end OnlineReachabilityPreservers.Maple
