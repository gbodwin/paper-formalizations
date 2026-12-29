import BodwinFlics.Spanning
import BodwinFlics.EndpointCount

/-! §2.2–2.3. Slots in a unit cycle. Extra vertices, if present, lengthen
only the final spacer. The proof includes the wrap-around edge. -/
namespace BodwinFlics
open SimpleGraph
variable {N n B : ℕ}

def slot (h : 4*B*n ≤ N) (u : Fin n) (i : Fin B) : Fin N :=
  ⟨4*B*u.val+i.val, by
    have hu := Nat.mul_le_mul_left (4*B) (show u.val+1 ≤ n from u.isLt)
    rw [Nat.mul_succ] at hu
    omega⟩

theorem slot_end (h : 4*B*n ≤ N) (u : Fin n) (i : Fin B) :
    (slot h u i).val + 3*B < N := by
  have hu := Nat.mul_le_mul_left (4*B) (show u.val+1 ≤ n from u.isLt)
  rw [Nat.mul_succ] at hu
  unfold slot
  simp only
  omega

theorem slot_order (h : 4*B*n ≤ N) {u v : Fin n} (huv : u < v) (i j : Fin B) :
    (slot h u i).val + 3*B < (slot h v j).val := by
  have hu := Nat.mul_le_mul_left (4*B) (show u.val+1 ≤ v.val from huv)
  rw [Nat.mul_succ] at hu
  simp only [slot]
  omega

theorem slot_eq (h : 4*B*n ≤ N) {u v : Fin n} {i j : Fin B}
    (he : slot h u i = slot h v j) : u = v ∧ i = j := by
  rcases lt_trichotomy u v with hl|heq|hr
  · have := slot_order h hl i j
    omega
  · subst v
    simp only [slot, Fin.mk.injEq] at he
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel he)⟩
  · have := slot_order h hr j i
    omega

theorem modular_step {u v : Fin N} (ha : (u-v).val = 1) :
    u.val = v.val+1 ∨ (u.val = 0 ∧ v.val+1 = N) := by
  by_cases h : v ≤ u
  · rw [Fin.sub_val_of_le h] at ha
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at ha
    omega

theorem arc_length {u v : Fin N} (p : (cycleGraph N).Walk u v) :
    (u.val ≤ v.val+p.length ∧ v.val ≤ u.val+p.length) ∨
      u.val+N ≤ v.val+p.length ∨ v.val+N ≤ u.val+p.length := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [Walk.length_cons]
    rcases cycleGraph_adj'.mp h with hf|hr
    · have := modular_step hf
      omega
    · have := modular_step hr
      omega

/-- Distinct clusters cost a whole spacer. Within one cluster the direct
integer gap is a lower bound for the length of every short connecting arc. -/
theorem short_arc (h : 4*B*n ≤ N) {u v : Fin n} {i j : Fin B}
    (p : (cycleGraph N).Walk (slot h u i) (slot h v j)) (hs : p.length ≤ 3*B) :
    u = v ∧ gap (i,j) ≤ p.length := by
  have h₁ := slot_end h u i
  have h₂ := slot_end h v j
  obtain ⟨ha,hb⟩ := (arc_length p).resolve_right (by omega)
  rcases lt_trichotomy u v with hl|heq|hr
  · have := slot_order h hl i j
    omega
  · subst v
    change 4*B*u.val+i.val ≤ 4*B*u.val+j.val+p.length at ha
    change 4*B*u.val+j.val ≤ 4*B*u.val+i.val+p.length at hb
    refine ⟨rfl,?_⟩
    change i.val - j.val + (j.val - i.val) ≤ p.length
    rcases le_total i.val j.val with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add]
      omega
    · rw [Nat.sub_eq_zero_of_le hle, add_zero]
      omega
  · have := slot_order h hr j i
    omega

theorem distinct_chord (h : 4*B*n ≤ N) {u v : Fin n} (hne : u ≠ v) (i j : Fin B) :
    ¬ (cycleGraph N).Adj (slot h u i) (slot h v j) := by
  intro ha
  have hlen : ha.toWalk.length ≤ 3*B := by
    simp only [Adj.toWalk,Walk.length_cons,Walk.length_nil]
    have := i.isLt
    omega
  exact hne (short_arc h ha.toWalk hlen).1

end BodwinFlics
