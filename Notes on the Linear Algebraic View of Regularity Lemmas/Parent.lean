import Rows
import Notes.Equal

namespace Balanced
open Certified Notes Sketch Finset
variable {n : ℕ}

def tolerance (e : ℚ) := e^2/4
def scale (e : ℚ) := ⌊1 / (tolerance e)^2⌋₊ + 2

theorem scale_eq (e : ℚ) : scale e = equalRounds e + 2 := by
  have cast : ((1 / tolerance e ^ 2 : ℚ):ℝ) = 1 / ((e:ℝ)^2/4)^2 := by
    simp [tolerance]
  have hf (a : ℚ) (ha : 0 ≤ a) : ⌊(a:ℝ)⌋₊ = ⌊a⌋₊ := by
    apply le_antisymm
    · apply Nat.le_floor
      have h := Nat.floor_le (show (0:ℝ) ≤ a by exact_mod_cast ha)
      exact_mod_cast h
    · apply Nat.le_floor
      exact_mod_cast Nat.floor_le ha
  unfold equalRounds rounds scale
  rw [← cast,hf _ (by positivity)]

structure Parent (n : ℕ) where
  classes : Parts (V n)
  B : Q n n
  j : ℕ

def Valid (E : EdgeList n) (e : ℚ) (t : Parent n) : Prop :=
  Partition t.classes ∧ t.classes.card ≤ 4^t.j ∧
  t.j ≤ steps (demand (scale e)) (equalRounds e) ∧
  Cut t.j (embed t.B) ∧
  OnBlocks (embed t.B) t.classes (fun p => (coeff t.B p:ℝ)) ∧
  topCut (demand (scale e) t.j) (embed (matrix E) - embed t.B) ≤
    ((e:ℝ)^2/4) * F (embed (matrix E))

def searched (E : EdgeList n) (e : ℚ) : Parent n :=
  let f := demand (scale e)
  let t := traceSolve (matrix E) (tolerance e) f
  ⟨cells t.2,t.1.sketch,steps f t.1.index⟩

/-- Shortcut 1 uses the zero matrix at relative tolerance at least one.
Shortcut 2 fits the adjacency matrix exactly within the first requested budget. -/
def parent (E : EdgeList n) (e : ℚ) : Parent n :=
  if 1 ≤ tolerance e then ⟨cells [],0,0⟩
  else if (keys E).card ≤ (scale e)^2 then ⟨twins E,matrix E,(scale e)^2⟩
  else searched E e

theorem cut_upper (A : R n n) (k : ℕ) : topCut k A ≤ F A := by
  refine csSup_le ⟨_,Geometry.zero_mem _ _ _ _⟩ ?_
  rintro _ ⟨B,_,h,rfl⟩
  exact Real.sqrt_le_sqrt (by linarith [(g n n).pyth h,(g n n).nn (A-B)])

theorem searched_valid (E : EdgeList n) {e : ℚ} (he : 0 < e) : Valid E e (searched E e) := by
  let f := demand (scale e)
  have hp : 0 < tolerance e := by unfold tolerance; positivity
  obtain ⟨ht,hc⟩ := trace_spec (matrix E) (tolerance e) f
  obtain ⟨hj,hm,hr,_⟩ := strong (matrix E) hp f
  rw [← ht] at hj hm hr
  have hs : ((tolerance e):ℝ) = (e:ℝ)^2/4 := by simp [tolerance]
  rw [hs] at hj hr
  refine ⟨cells_partition _,?_,hj,hm,constant hc,hr⟩
  exact (cells_card _).trans (Nat.pow_le_pow_right (by decide) hc.1)

theorem parent_valid (E : EdgeList n) {e : ℚ} (he : 0 < e) : Valid E e (parent E e) := by
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  have hs : ((tolerance e):ℝ) = (e:ℝ)^2/4 := by simp [tolerance]
  unfold parent
  split
  · next h =>
    have hz : Carries 0 (0:Q n n) [] := ⟨le_rfl,by simp,fun K _ => by simp⟩
    refine ⟨cells_partition _,cells_card [],Nat.zero_le _,?_,constant hz,?_⟩
    · simp only [embed_zero]; exact .zero _
    · simp only [embed_zero,sub_zero]
      refine (cut_upper _ _).trans (le_mul_of_one_le_left ((g n n).size_nn _) ?_)
      rw [← hs]
      exact_mod_cast h
  · next h =>
    split
    · next hc =>
      have h1 : 1 ≤ equalRounds e := by
        apply Nat.le_floor
        rw [Nat.cast_one,one_le_div (by positivity)]
        have hl : (e:ℝ)^2/4 < 1 := by rw [← hs]; exact_mod_cast lt_of_not_ge h
        nlinarith [show 0 < (e:ℝ)^2/4 by positivity]
      have hle : (scale e)^2 ≤ steps (demand (scale e)) (equalRounds e) := by
        simpa [steps,demand] using (steps_mono (demand (scale e)) h1)
      refine ⟨twins_partition _,?_,hle,.mono hc (exact_cut E),exact_blocks E,?_⟩
      · exact card_image_le.trans (hc.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)
      · simp only [sub_self]
        refine (cut_upper _ _).trans ?_
        rw [show F (0:R n n) = 0 from by simp [F,Geometry.size,Geometry.zero_left]]
        exact mul_nonneg (by positivity) ((g n n).size_nn _)
    · exact searched_valid E he
end Balanced
