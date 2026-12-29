import Spanning.CliqueFrame

namespace Spanning.Lower.Frame
open Finset
variable {n r p : ℕ} (F : Frame n r) (T : Program n p 0) (σ : Labels n)

def exposed (U : Finset (Vertex n)) (f : Fin r → Vertex n) :=
  univ.filter fun i => f i ∈ U

theorem exposed_size (U : Finset (Vertex n)) {f : Fin r → Vertex n}
    (m : Function.Injective f) : (exposed U f).card ≤ U.card :=
  card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ e => m e)

def hit (U : Finset (Vertex n)) :=
  (exposed U (σ ∘ F.A) ×ˢ (univ : Finset (Fin r))) ∪
  ((univ : Finset (Fin r)) ×ˢ (exposed U (σ ∘ F.B) ∪ exposed U (σ ∘ F.D)))

theorem hit_count (U : Finset (Vertex n)) (c : U.card ≤ 2*p) :
    (F.hit σ U).card ≤ 6*p*r := by
  apply (card_union_le ..).trans
  rw [card_product,card_product,card_univ,Fintype.card_fin]
  have a := (exposed_size U (σ.injective.comp F.ai)).trans c
  have b := (exposed_size U (σ.injective.comp F.bi)).trans c
  have d := (exposed_size U (σ.injective.comp F.di)).trans c
  apply (Nat.add_le_add (Nat.mul_le_mul_right r a)
    (Nat.mul_le_mul_left r ((card_union_le ..).trans (Nat.add_le_add b d)))).trans
  rw [Nat.mul_comm r]
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

theorem avoid {U : Finset (Vertex n)} {z : Cell r} (m : z ∉ F.hit σ U) :
    σ (F.A z.1) ∉ U ∧ σ (F.B z.2) ∉ U ∧ σ (F.D z.2) ∉ U := by
  simpa [hit,exposed] using m

noncomputable def accepted :=
  (univ : Finset (Cell r)).filter fun z =>
    respond (F.base σ) T (σ (F.A z.1)) (σ (F.B z.2)) = true

theorem key_cases {a b c d : Vertex n} (h : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with x|x <;> rcases le_total c d with y|y <;>
    simp only [key,min_eq_left x,max_eq_right x,min_eq_right x,max_eq_left x,
      min_eq_left y,max_eq_right y,min_eq_right y,max_eq_left y,Prod.mk.injEq] at h <;>
    (obtain ⟨rfl,rfl⟩ := h; simp)

theorem count_correct {k : ℕ} {w : Cell r} (h : Correct (F.test σ w) T k true)
    (eq : respond (F.test σ w) T = respond (F.base σ) T) :
    (F.accepted T σ).card ≤ k := by
  obtain ⟨H,_,size,ans⟩ := h
  apply le_trans _ size
  apply card_le_card_of_injOn (fun z => key (σ (F.A z.1)) (σ (F.B z.2)))
  · intro z m
    have a := (mem_filter.mp m).2
    rw [← eq] at a
    exact (ans _ _ (fun _ => F.inner σ z w)).mp a
  · intro z _ w _ e
    rcases key_cases e with h|h
    · exact Prod.ext (F.ai (σ.injective h.1)) (F.bi (σ.injective h.2))
    · exact (F.ab _ _ (σ.injective h.1)).elim

end Spanning.Lower.Frame
