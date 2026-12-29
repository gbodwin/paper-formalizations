import PartialEFT.Full

namespace PartialEFT.Graph
open Finset
variable {E X : Type} [LinearOrder E] {m : ℕ}

/-- Sampling independently with the exact rational rate |A|/m. -/
def drawn (A : Finset (Fin m)) (c : E → Fin m) (S : Finset X) (T : X → Finset E) :=
  S.filter (fun x => ∀ e ∈ T x, c e ∈ A)

variable [Fintype E]

theorem color_fibers (A : Finset (Fin m)) (T : Finset E) :
    (univ.filter (fun c : E → Fin m => ∀ e ∈ T, c e ∈ A)).card * m^T.card =
      A.card^T.card * m^Fintype.card E := by
  let S (e : E) : Finset (Fin m) := if e ∈ T then A else univ
  have eq : univ.filter (fun c : E → Fin m => ∀ e ∈ T, c e ∈ A) = Fintype.piFinset S := by
    ext c
    rw [mem_filter,and_iff_right (mem_univ _),Fintype.mem_piFinset]
    constructor
    · intro h e
      by_cases he : e ∈ T
      · simp [S,he,h e he]
      · simp [S,he]
    · intro h e he
      simpa [S,he] using h e
  have mult (n : ℕ) : n^T.card = ∏ e : E, if e ∈ T then n else 1 := by
    rw [← prod_filter]
    simp
  rw [eq,Fintype.card_piFinset,mult,mult A.card,← prod_mul_distrib,
    show m^Fintype.card E = ∏ _e : E, m by simp,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ T <;> simp [S,he]

theorem total_drawn (A : Finset (Fin m)) (S : Finset X) (T : X → Finset E) (j : ℕ)
    (size : ∀ x ∈ S, (T x).card = j) :
    (∑ c : E → Fin m, (drawn A c S T).card) * m^j =
      S.card * A.card^j * m^Fintype.card E := by
  unfold drawn
  simp_rw [card_filter]
  rw [sum_comm,sum_mul]
  calc
    _ = ∑ _x ∈ S, A.card^j * m^Fintype.card E := by
      apply sum_congr rfl
      intro x h
      rw [← size x h]
      have eq := color_fibers A (T x)
      rw [card_filter] at eq
      refine Eq.trans ?_ eq
      apply congrArg (· * m^(T x).card)
      apply sum_congr rfl
      intro c _
      by_cases h : ∀ e ∈ T x, c e ∈ A <;> simp [h]
    _ = _ := by simp [mul_assoc]

end PartialEFT.Graph
