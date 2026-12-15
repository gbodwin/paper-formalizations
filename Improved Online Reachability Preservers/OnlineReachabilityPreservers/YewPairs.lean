import OnlineReachabilityPreservers.YewSwitch

/-! The off-diagonal second moment counts switches, with no charge for isolated corners. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {L : Type}

noncomputable def switches (f : L → Corner rows) (s : Finset L) :=
  ((s ×ˢ s).filter fun e => (f e.1).y = (f e.2).y) \ s.diag

theorem switched {f : L → Corner rows} {s : Finset L} {a b : L} :
    (a,b) ∈ switches f s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ (f a).y = (f b).y := by
  simp only [switches,mem_sdiff,mem_filter,mem_product,mem_diag]
  tauto

theorem moments (f : L → Corner rows) (s : Finset L) (Y : Finset (Fin n))
    (inside : ∀ a ∈ s, (f a).y ∈ Y) :
    let d := fun y => (s.filter fun a => (f a).y = y).card
    (∑ y ∈ Y, d y) = s.card ∧
      (∑ y ∈ Y, (d y)^2) = (switches f s).card + s.card := by
  intro d
  let U := (s ×ˢ s).filter fun e => (f e.1).y = (f e.2).y
  have sub : s.diag ⊆ U := by
    rintro ⟨a,b⟩ m
    obtain ⟨ha,e⟩ := mem_diag.mp m
    change a = b at e
    subst b
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,rfl⟩
  have count : (switches f s).card + s.card = U.card := by
    simpa only [diag_card,switches,U] using card_sdiff_add_card_eq_card sub
  refine ⟨(card_eq_sum_card_fiberwise (s := s) (t := Y) (f := fun a => (f a).y) inside).symm,?_⟩
  rw [count,card_eq_sum_card_fiberwise (s := U) (t := Y) (f := fun e => (f e.1).y)
    (fun _ h => inside _ (mem_product.mp (mem_filter.mp h).1).1)]
  refine sum_congr rfl fun y _ => ?_
  let A := s.filter fun a => (f a).y = y
  have rect : U.filter (fun e => (f e.1).y = y) = A ×ˢ A := by
    ext ⟨a,b⟩
    simp only [U,A,mem_filter,mem_product]
    grind
  rw [rect,card_product,sq]

end OnlineReachabilityPreservers.Yew
