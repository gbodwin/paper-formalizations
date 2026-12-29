import Spanning.Dice
import Mathlib.Tactic.FieldSimp

/-! Printed pp. 6–7. The two levels of rejection sampling, using rational
one-attempt masses and normalizing by the total acceptance probability. -/
namespace Spanning.Sampling
open Finset
variable {V : Type} {group : Finset V} {d : V → ℕ} {B : ℕ}

def total (group : Finset V) (d : V → ℕ) := ∑ x ∈ group, d x

/-- A uniform vertex followed by an independent d(x)/B acceptance test. -/
def tryVertex (group : Finset V) (d : V → ℕ) (B : ℕ) (x : V) : ℚ :=
  1 / (group.card : ℚ) * (d x / (B : ℚ))

def accept (group : Finset V) (d : V → ℕ) (B : ℕ) : ℚ :=
  ∑ x ∈ group, tryVertex group d B x

theorem accept_eq (group : Finset V) (d : V → ℕ) (B : ℕ) :
    accept group d B = (total group d : ℚ) / (group.card * (B : ℚ)) := by
  unfold accept tryVertex total
  simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul,Nat.cast_sum,mul_inv]
  ring

structure Band (group : Finset V) (d : V → ℕ) (B : ℕ) : Prop where
  live : group.Nonempty
  pos : 0 < B
  deg : ∀ x ∈ group, B ≤ 2 * d x ∧ d x < B

theorem Band.bounds (g : Band group d B) :
    group.card * B ≤ 2 * total group d ∧ total group d ≤ group.card * B := by
  unfold total
  rw [mul_sum]
  constructor
  · simpa using sum_le_sum (s := group) (fun x h => (g.deg x h).1)
  · simpa using sum_le_sum (s := group) (fun x h => (g.deg x h).2.le)

theorem Band.accept (g : Band group d B) :
    1/2 ≤ Sampling.accept group d B ∧ Sampling.accept group d B ≤ 1 := by
  have u := Nat.mul_pos (card_pos.mpr g.live) g.pos
  have h : 0 < (group.card : ℚ) * B := by exact_mod_cast u
  rw [accept_eq,le_div_iff₀ h,div_le_iff₀ h,one_mul]
  have a : (group.card : ℚ)*B ≤ 2*(total group d : ℚ) := by exact_mod_cast g.bounds.1
  exact ⟨by linarith,by exact_mod_cast g.bounds.2⟩

/-- Choose a group proportional to its degree sum, repeat within that group
until acceptance, and choose one of the accepted vertex's incident edges. -/
def oriented (D : ℕ) (group : Finset V) (d : V → ℕ) (B : ℕ) (x : V) : ℚ :=
  (total group d : ℚ)/D * (tryVertex group d B x / accept group d B) * (1/(d x : ℚ))

theorem Band.uniform (g : Band group d B) (D : ℕ) {x : V} (xg : x ∈ group) :
    oriented D group d B x = 1/(D : ℚ) := by
  have hc : 0 < (group.card : ℚ) := by exact_mod_cast card_pos.mpr g.live
  have hb : 0 < (B : ℚ) := by exact_mod_cast g.pos
  have hd : 0 < (d x : ℚ) := by
    have h := (g.deg x xg).1
    have b := g.pos
    exact_mod_cast (show 0 < d x by omega)
  have ht : 0 < (total group d : ℚ) := by
    have a := g.bounds.1
    have b := Nat.mul_pos (card_pos.mpr g.live) g.pos
    exact_mod_cast (show 0 < total group d by omega)
  unfold oriented tryVertex
  rw [accept_eq]
  by_cases dz : D = 0
  · simp [dz]
  · have nd : (D : ℚ) ≠ 0 := by exact_mod_cast dz
    field_simp

/-- Each edge has one or two orientations. Each orientation survives with
probability reciprocal to its multiplicity. -/
def kept (D m : ℕ) : ℚ := (m : ℚ) * (1/(D : ℚ)) * (1/(m : ℚ))

theorem kept_eq (D : ℕ) {m : ℕ} (h : 0 < m) : kept D m = 1/(D : ℚ) := by
  have hm : 0 < (m : ℚ) := by exact_mod_cast h
  unfold kept
  field_simp

variable {A : Type} {E : Finset A} {mult : A → ℕ}

theorem edge_sampling (live : E.Nonempty) (valid : ∀ e ∈ E, 1 ≤ mult e ∧ mult e ≤ 2) :
    let D := total E mult
    let p := ∑ e ∈ E, kept D (mult e)
    (1/2 ≤ p ∧ p ≤ 1) ∧ ∀ e ∈ E, kept D (mult e) / p = 1/(E.card : ℚ) := by
  intro D p
  have a : E.card ≤ D := by
    simpa [D,total] using sum_le_sum (s := E) (fun e h => (valid e h).1)
  have b : D ≤ E.card * 2 := by
    simpa [D,total] using sum_le_sum (s := E) (fun e h => (valid e h).2)
  have hd : 0 < (D : ℚ) := by exact_mod_cast lt_of_lt_of_le (card_pos.mpr live) a
  have hc : 0 < (E.card : ℚ) := by exact_mod_cast card_pos.mpr live
  have hp : p = (E.card : ℚ) / D := by
    unfold p
    rw [sum_congr (s₂ := E) (g := fun _ => 1/(D : ℚ)) rfl (fun e h =>
      kept_eq D (valid e h).1)]
    simp [div_eq_mul_inv]
  rw [hp]
  constructor
  · rw [le_div_iff₀ hd,div_le_iff₀ hd,one_mul]
    have b' : (D : ℚ) ≤ (E.card : ℚ)*2 := by exact_mod_cast b
    exact ⟨by linarith,by exact_mod_cast a⟩
  · intro e he
    rw [kept_eq D (valid e he).1]
    field_simp

end Spanning.Sampling
