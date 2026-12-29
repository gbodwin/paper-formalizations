import Spanning.Color
import Spanning.Records
import Mathlib.Data.Nat.Log

namespace Spanning.Color
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {w : V → ℕ}
  {F : Finset ℕ} {v : V}

instance (G : Graph V) (u v : V) : Decidable (Link G u v) := by
  unfold Link
  infer_instance

def hood (G : Graph V) (v : V) := univ.filter fun x => x = v ∨ Link G v x

def pick (G : Graph V) (F : Finset ℕ) (w : V → ℕ) (v : V) : List V → Option V
| [] => none
| x :: xs => if w x ∉ F ∧ Link G v x then some x else pick G F w v xs

noncomputable def assign (G : Graph V) (F : Finset ℕ) (w : V → ℕ) (v : V) :=
  if w v ∉ F then some v else pick G F w v univ.toList

omit [Fintype V] in
theorem pick_none {xs : List V} (h : pick G F w v xs = none) :
    ∀ x ∈ xs, Link G v x → w x ∈ F := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [pick] at h
    split at h
    · contradiction
    · rename_i no
      intro x hx e
      rcases List.mem_cons.mp hx with rfl|t
      · by_contra n
        exact no ⟨n,e⟩
      · exact ih h x t e

omit [Fintype V] in
theorem pick_some {x : V} {xs : List V} (h : pick G F w v xs = some x) :
    w x ∉ F ∧ Link G v x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [pick] at h
    split at h
    · rename_i ok
      exact Option.some.inj h ▸ ok
    · exact ih h

theorem miss_hood (h : assign G F w v = none) : ∀ x ∈ hood G v, w x ∈ F := by
  rw [assign] at h
  split at h
  · contradiction
  · rename_i no
    intro x hx
    rcases (mem_filter.mp hx).2 with rfl|e
    · exact not_not.mp no
    · exact pick_none h _ (by simp) e

theorem assign_cover (h : ∀ v, assign G F w v ≠ none) :
    Covered G (fun v => (assign G F w v).getD v) := by
  intro v
  have a := h v
  unfold assign at *
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i no
    simp only [ite_eq_right no] at a
    cases z : pick G F w v univ.toList with
    | none => exact False.elim (a z)
    | some x => exact Or.inr (pick_some z).2

noncomputable def unclustered (G : Graph V) (targets : Finset V) (D s : ℕ) :=
  (words V (range D)).filter fun w => ∃ v ∈ targets, assign G (range (D-s)) w v = none

theorem threshold (G : Graph V) (targets : Finset V) (D s j : ℕ) (jp : 0 < j)
    (high : ∀ v ∈ targets, D*j ≤ (hood G v).card*s) :
    2^j * (unclustered G targets D s).card ≤ targets.card * (words V (range D)).card := by
  by_cases small : D ≤ s
  · have empty : unclustered G targets D s = ∅ := by
      ext w
      simp [unclustered,assign,Nat.sub_eq_zero_of_le small]
    simp [empty]
  let F := range (D-s)
  let E := range D
  have sub : F ⊆ E := range_mono (Nat.sub_le _ _)
  have ok : ∀ v ∈ targets, E.card*j ≤ (hood G v).card*(E.card-F.card) := by
    intro v hv
    simpa only [E,F,card_range,Nat.sub_sub_self (Nat.le_of_not_ge small)] using high v hv
  apply le_trans _ (all_vertices sub jp targets (hood G)
    (fun v _ => ⟨v,by simp [hood]⟩) ok)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨we,v,hv,h⟩ := mem_filter.mp hw
  refine mem_biUnion.mpr ⟨v,hv,Fintype.mem_piFinset.mpr ?_⟩
  intro x
  split
  · exact miss_hood h _ (by assumption)
  · exact Fintype.mem_piFinset.mp we x

/-- Independent choices of min(1,100 C L / D), L the binary ceiling log.
The bound counts the union of the unclustered events directly. -/
theorem claim_4_1 (G : Graph V) (D C : ℕ) (hn : 1 < Fintype.card V)
    (degree : ∀ v, D ≤ C * (hood G v).card) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    2^(25*L) * (unclustered G univ D (100*C*L)).card ≤ n * (words V (range D)).card := by
  intro n L
  change 2^(25*L) * (unclustered G univ D (100*C*L)).card ≤ (univ : Finset V).card * (words V (range D)).card
  apply threshold G _ _ _ _ (Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn))
  intro v _
  have h := Nat.mul_le_mul_right (25*L) (degree v)
  apply le_trans h
  calc
    _ = (hood G v).card * (25*C*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end Spanning.Color
