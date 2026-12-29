import RetryBound
namespace MLWAS.Continuous.GridLimit
open Finset
open scoped Classical
noncomputable section

abbrev V (m : ℕ) := Bool ⊕ Fin (m+1)
variable {m : ℕ}
def a (m : ℕ) : V m := .inl false
def b (m : ℕ) : V m := .inl true
def left (i : Fin (m+1)) : Sym2 (V m) := s(a m,Sum.inr i)
def right (i : Fin (m+1)) : Sym2 (V m) := s(Sum.inr i,b m)
def frac (i : Fin (m+1)) : ℝ := ((i.val:ℝ)+1)/2^m

theorem pos (i : Fin (m+1)) : 0 < frac i := by unfold frac; positivity

theorem le (i : Fin (m+1)) : frac i ≤ 1 := by
  have h : i.val+1 ≤ 2^m := i.isLt.trans_le (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^m)).mpr
  rw [one_mul]
  exact_mod_cast h

def w (e : Sym2 (V m)) : ℝ :=
  if h : ∃ i, left i = e then frac h.choose else 1

def graph (m : ℕ) : Graph (V m) where
  E := univ.image left ∪ univ.image right
  W := 1
  pos := zero_le_one
  w := w
  loopless x := by
    cases x <;> simp [left,right,a,b]
  bounds e _ := by
    unfold w
    split
    · exact ⟨pos _,le _⟩
    exact ⟨one_pos,le_rfl⟩

theorem weight_left (i : Fin (m+1)) : (graph m).w (left i) = frac i := by
  have e : ∃ j, left j = left i := ⟨i,rfl⟩
  change w _ = _
  rw [w,dite_eq_left e]
  have inj : Function.Injective (left (m:=m)) := by
    intro j k u
    simpa [left,a] using u
  exact congrArg frac (inj e.choose_spec)

theorem weight_right (i : Fin (m+1)) : (graph m).w (right i) = 1 := by
  have e : ¬ ∃ j, left j = right i := by simp [left,right,a,b]
  change w _ = _
  exact dite_eq_right e

theorem lm (i : Fin (m+1)) : left i ∈ (graph m).E :=
  mem_union_left _ (mem_image_of_mem left (mem_univ i))

theorem rm (i : Fin (m+1)) : right i ∈ (graph m).E :=
  mem_union_right _ (mem_image_of_mem right (mem_univ i))

theorem time (i : Fin (m+1)) : frac i + 1 ∈ dates (graph m) (a m) (b m) := by
  have path : Walk (graph m) (graph m).E (a m) (b m) (frac i + 1) := by
    rw [← weight_left i,← weight_right i]
    exact Walk.cons (lm i) (Walk.edge (rm i))
  have r : Within (graph m) (graph m).E (a m) (b m) (frac i+1) := ⟨_,le_rfl,path⟩
  have d := nonneg Subset.rfl (dist0_spec r).1
  refine dates_iff.mpr ⟨path,?_⟩
  change frac i + 1 ≤ _ + 2*1
  linarith [le i]

theorem distinct (m : ℕ) : m+1 ≤ (dates (graph m) (a m) (b m)).card := by
  let t : Fin (m+1) → ℝ := fun i => frac i+1
  have inj : Function.Injective t := by
    intro i j e
    have f : frac i = frac j := add_right_cancel e
    have g := (div_left_inj' (by positivity : (2:ℝ)^m ≠ 0)).mp f
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_right_cancel g))
  have s : univ.image t ⊆ dates (graph m) (a m) (b m) :=
    image_subset_iff.mpr (fun i _ => time i)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card s

def Grid (m : ℕ) (δ : ℝ) (D : ℕ) :=
  0 < δ ∧ ∀ e ∈ (graph m).E, ∃ k : ℕ, 1 ≤ k ∧ k ≤ D ∧ (graph m).w e = δ*k

theorem grid_bound {δ : ℝ} {D : ℕ} (h : Grid m δ D) : 2^m ≤ D := by
  obtain ⟨i,p,_,s⟩ := h.2 _ (lm 0)
  obtain ⟨j,_,q,t⟩ := h.2 _ (rm 0)
  rw [weight_left] at s
  simp only [frac,Fin.val_zero,Nat.cast_zero,zero_add] at s
  rw [weight_right] at t
  have u : δ ≤ 1/(2:ℝ)^m := s.symm ▸ le_mul_of_one_le_right h.1.le
    (show (1:ℝ) ≤ i by exact_mod_cast p)
  have v : 1 ≤ 1/(2:ℝ)^m * D := t.le.trans (mul_le_mul u (by exact_mod_cast q) (by positivity) (by positivity))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul] at v
  exact_mod_cast v

theorem obstruction (m : ℕ) :
    Fintype.card (V m) = m+3 ∧ (graph m).W = 1 ∧
    (∃ e ∈ (graph m).E, (graph m).w e = 1) ∧ m+1 < width (graph m) ∧
    ∀ δ D, Grid m δ D → 2^m ≤ D := by
  refine ⟨?_,rfl,⟨_,rm 0,weight_right 0⟩,(distinct m).trans_lt (date_count ..),fun _ _ => grid_bound⟩
  simp [V]; omega
end
end MLWAS.Continuous.GridLimit
