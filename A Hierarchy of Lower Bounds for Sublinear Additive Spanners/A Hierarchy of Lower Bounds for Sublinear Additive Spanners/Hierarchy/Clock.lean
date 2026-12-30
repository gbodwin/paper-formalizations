import Hierarchy.Frame

/-! §6. Cycle through b components. In each component use the two
alternating labels of a Frame. Thus the period is 2b. -/
set_option autoImplicit false
namespace Hierarchy.Shortcut
variable {b L : ℕ} {P S X : Type}
variable (hb : 0 < b)

def phase (i : ℕ) : Fin b := ⟨i % b, Nat.mod_lt i hb⟩

def ticks (j : Fin b) : ℕ → ℕ
  | 0 => 0
  | i+1 => ticks j i + if i % b = j.val then 1 else 0

theorem tick_step (j : Fin b) (i : ℕ) :
    ticks j (i+1) = ticks j i + if phase hb i = j then 1 else 0 := by
  simp [ticks, phase, Fin.ext_iff]

theorem ticks_le (j : Fin b) (i : ℕ) : ticks j i ≤ i := by
  induction i with
  | zero => simp [ticks]
  | succ i ih => rw [ticks]; split <;> omega

theorem ticks_mono (j : Fin b) : Monotone (ticks j) := by
  apply monotone_nat_of_le_succ
  intro i; rw [ticks]; omega

theorem touched (j : Fin b) (a : ℕ) : ticks j a + 1 ≤ ticks j (a+b) := by
  have hb' : 0 < b := Nat.zero_lt_of_lt j.isLt
  have h : ∃ i, a ≤ i ∧ i < a+b ∧ i % b = j.val := by
    have e := Nat.mod_add_div a b
    have e' := Nat.mod_lt a hb'
    by_cases h : a % b ≤ j.val
    · refine ⟨j.val+b*(a/b), by omega, by omega, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    · refine ⟨j.val+b*(a/b+1), ?_, ?_, ?_⟩
      · rw [Nat.mul_add]; omega
      · rw [Nat.mul_add]; omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  obtain ⟨i,hi,hl,hj⟩ := h
  apply le_trans _ (ticks_mono j (show i+1 ≤ a+b from hl))
  simp only [ticks, hj, ↓reduceIte]
  exact Nat.add_le_add_right (ticks_mono j hi) _

theorem twice (j : Fin b) {a z : ℕ} (h : a + 2*b ≤ z) :
    ticks j a + 2 ≤ ticks j z := by
  have := touched j a
  have := touched j (a+b)
  have := ticks_mono j (show a+b+b ≤ z by omega)
  omega

variable (F : Frame P S X L)

theorem downhill (s t : S) (f g : Bool → P) {i : ℕ} (hi : i < L) :
    F.score s f (i+1) (F.pos t g (i+1)) < F.score s f i (F.pos t g i) ∨
    (F.score s f (i+1) (F.pos t g (i+1)) = F.score s f i (F.pos t g i) ∧
      g (side i) = f (side i)) := by
  obtain ⟨ok,e⟩ := F.follows t g i hi
  have h := F.compare s f _ _ _ hi ok
  rw [e] at h
  exact h.imp_right fun ⟨a,b,_⟩ => ⟨a,b⟩

theorem desc (s t : S) (f g : Bool → P) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    F.score s f j (F.pos t g j) ≤ F.score s f i (F.pos t g i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := downhill F s t f g (i := j) hj
    have := ih (by omega)
    omega

theorem rigidity {s t : S} {f g : Bool → P} {i z : ℕ} (h : i+2 ≤ z) (hz : z ≤ L)
    (a : F.pos s f i = F.pos t g i) (e : F.pos s f z = F.pos t g z) : s = t ∧ f = g := by
  have l := downhill F s t f g (i := i) (by omega)
  have l' := downhill F s t f g (i := i+1) (by omega)
  have m := desc F s t f g (show i+1+1 ≤ z from h) hz
  rw [← a, F.zero _ _ _ (by omega)] at l
  rw [← e, F.zero _ _ _ hz] at m
  have p := (l.resolve_left (by omega)).2
  have q := (l'.resolve_left (by omega)).2
  rw [side_next] at q
  have he : f = g := by
    funext u
    cases hs : side i <;> rw [hs] at p q <;> cases u <;> first | exact p.symm | exact q.symm
  subst g
  exact ⟨F.start f i (by omega) a,rfl⟩

end Hierarchy.Shortcut
