import Spanning.RankColor

namespace Spanning.Shuffle
open Random Finset
variable {n D w : ℕ}

theorem lottery_compiled (I : Input n) (dp : 0 < D) (k j : ℕ)
    (large : n ≤ 2^w) (wide : D ≤ 2^w) (loss : Option (Prepare.Tape n) → ℚ)
    (bad : loss none = 1) (pos : ∀ t, 0 ≤ loss t) :
    average (fun x : Seed j w (n*min k n+n) => loss (Random.fixed x (lottery I dp k))) ≤
      expectation (Prepare.domain I D) (fun z => loss (some (truncate k z))) +
        ((n*min k n+n:ℕ):ℚ)/2^j := by
  have h := draw_budget I dp k large wide
  rw [fixed_law j loss bad h]
  apply le_trans (Program.compare pos j h)
  rw [lottery_ideal]

theorem sample_short (I : Input n) (v : Vertex n) (k : ℕ) (t : List ℕ) :
    sample I v k (t.take k) = sample I v k t := by
  rw [sample,sample,List.take_of_length_le (show (t.take k).length ≤ k by simp)]

theorem ordered_short (I : Input n) (k : ℕ) (p : Prepare.Tape n) :
    ordered I k (truncate k p).2 = ordered I k p.2 := by
  simp only [ordered,truncate,sample_short]

open Prepare Color
def Good (I : Input n) (m : Mode) (D C r : ℕ) (p : Prepare.Tape n) :=
  Regular.Decodes m I (some (realize I m D C r p).val) (output I m D C r p) ∧
  (realize I m D C r p).steps ≤ Prepare.budget n (samples n C r) ∧
  joint I m D C r p

theorem truncate_good (I : Input n) (m : Mode) (D C r : ℕ) (p : Prepare.Tape n) :
    Good I m D C r (truncate (samples n C r) p) ↔ Good I m D C r p := by
  simp only [Good,joint,realize,output,incidences,ordered,truncate,sample_short]

open Classical in
noncomputable def penalty (I : Input n) (m : Mode) (D C r : ℕ) : Option (Prepare.Tape n) → ℚ
| none => 1
| some p => if Good I m D C r p then 0 else 1

open Classical in
theorem indicator {X : Type} {E : Finset X} (live : E.Nonempty) (q : ℕ) (pos : 0 < q)
    (P : X → Prop) (g : X → ℚ) (tail : q*(E.filter fun z => ¬P z).card ≤ E.card)
    (law : ∀ z ∈ E, g z = if P z then 0 else 1) : expectation E g ≤ 1/(q:ℚ) := by
  have a : (∑ z ∈ E, g z) = ((E.filter fun z => ¬P z).card:ℚ) := by
    have e : (∑ _ ∈ E.filter (fun z => ¬P z), (1:ℚ)) =
        ((E.filter fun z => ¬P z).card:ℚ) := by simp
    rw [← e,sum_filter]
    apply sum_congr rfl
    intro z hz
    rw [law z hz]
    by_cases h : P z <;> simp [h]
  have ep : (0:ℚ) < E.card := by exact_mod_cast card_pos.mpr live
  have qp : (0:ℚ) < q := by exact_mod_cast pos
  rw [expectation,a,div_le_div_iff₀ ep qp,one_mul,mul_comm]
  exact_mod_cast tail

end Spanning.Shuffle
