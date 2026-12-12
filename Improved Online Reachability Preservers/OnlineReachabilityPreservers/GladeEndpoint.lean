import OnlineReachabilityPreservers.GladeStrip

/-! Endpoint charges also handle rows with many returns through few points. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V] {rank : V → ℕ}
  {F : Finset (V × V)}

def support (F : Finset (V × V)) := F.image Prod.fst ∪ F.image Prod.snd

def weight (F : Finset (V × V)) : ℕ :=
  min (3*(support F).card + 7*F.card)
    (24*min (F.image Prod.fst).card (F.image Prod.snd).card)

theorem cover (C : Finset V) (meet : ∀ e ∈ F, e.1 ∈ C ∨ e.2 ∈ C) :
    Pays F (24*C.card) := by
  refine ⟨fun _ => C,by simp [mul_comm,mul_left_comm,mul_assoc],?_⟩
  intro f e m l r
  exact ((meet e m).elim l r).elim

theorem score (inc : ∀ e ∈ F, rank e.1 < rank e.2) : Pays F (weight F) := by
  have all : Pays F (3*(support F).card + 7*F.card) :=
    bound inc (fun e m => ⟨mem_union_left _ (mem_image_of_mem _ m),mem_union_right _ (mem_image_of_mem _ m)⟩)
  have left : Pays F (24*(F.image Prod.fst).card) :=
    cover _ (fun e m => .inl (mem_image_of_mem _ m))
  have right : Pays F (24*(F.image Prod.snd).card) :=
    cover _ (fun e m => .inr (mem_image_of_mem _ m))
  unfold weight
  rcases min_choice (3*(support F).card + 7*F.card) (24*min (F.image Prod.fst).card (F.image Prod.snd).card) with e|e
  · rw [e]; exact all
  rw [e]
  rcases min_choice (F.image Prod.fst).card (F.image Prod.snd).card with h|h
  · rw [h]; exact left
  rw [h]; exact right

theorem average {I : Type*} [Fintype I] (G : I → Finset (V × V)) (r : I → V → ℕ)
    (inc : ∀ i, ∀ e ∈ G i, r i e.1 < r i e.2) :
    ∃ f : Perm V, ∃ D : I → Finset V, 24*(∑ i, (D i).card) ≤ ∑ i, weight (G i) ∧
      ∀ i, ∀ e ∈ G i, e.1 ∉ D i → e.2 ∉ D i → f e.1 < f e.2 := by
  classical
  choose D cost ok using fun i => score (inc i)
  suffices ∃ f, 24*(∑ i, (D i f).card) ≤ ∑ i, weight (G i) by
    obtain ⟨f,paid⟩ := this
    exact ⟨f,fun i => D i f,paid,fun i => ok i f⟩
  by_contra! fail
  have upper := sum_le_sum (s := univ) fun i _ => cost i
  rw [← mul_sum,← sum_mul,sum_comm] at upper
  have lower := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Perm V)).Nonempty)
    (fun f _ => fail f)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,mul_comm (Fintype.card (Perm V))] at lower
  exact lower.not_ge upper

end OnlineReachabilityPreservers.Detour.Glade
