import ShortcutComm.Labels

/-! Sparse update messages for §§4.3.2–4.3.3.
The speaker holds a target table computed before the message starts.
Each changed entry is sent once and the terminal symbol costs a full word. -/

namespace ShortcutComm.Labels
open Protocol

noncomputable section

variable {V B : Type} [Fintype V] {D : ℕ} {s t : Lab V}

def mass (s : Lab V) : ℕ := ∑ x, s x

def changes (s t : Lab V) : Finset V := Finset.univ.filter fun x => s x ≠ t x

theorem mem_changes {x : V} : x ∈ changes s t ↔ s x ≠ t x := by simp [changes]

theorem changes_comm (s t : Lab V) : changes s t = changes t s := by
  ext; simp only [mem_changes, ne_comm]

theorem changes_pos (h : s ≠ t) : 0 < (changes s t).card := by
  by_contra hn
  apply h
  funext x
  by_contra hx
  exact hn (Finset.card_pos.mpr ⟨x, mem_changes.mpr hx⟩)

def Bounded (D : ℕ) (s : Lab V) : Prop := ∀ x, s x ≤ D

omit [Fintype V] in
theorem sum_le (u : Finset V) (h : s ≤ t) :
    (∑ x ∈ u, s x) ≤ ∑ x ∈ u, t x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a) ih

theorem mass_le (h : Bounded D s) : mass s ≤ Fintype.card V * D := by
  apply le_trans (sum_le Finset.univ (t := fun _ => D) h)
  rw [Finset.sum_const_nat (m := D) (fun _ _ => rfl), Finset.card_univ]

theorem mass_changes (h : s ≤ t) : (changes s t).card + mass s ≤ mass t := by
  rw [changes, Finset.card_filter, mass, mass, ← Finset.sum_add_distrib]
  apply sum_le
  intro x
  have hst : s x ≤ t x := h x
  by_cases he : s x = t x
  · simp [he]
  · simp only [he, ne_eq, not_false_eq_true, ↓reduceIte]; omega

abbrev Word (V : Type) (D : ℕ) := Option (V × Fin (D+1))

def wordBits (V : Type) [Fintype V] (D : ℕ) := width (Word V D)

theorem wordBits_le (h : D ≤ Fintype.card V) :
    wordBits V D ≤ 2 * Nat.clog 2 (Fintype.card V + 1) := by
  rw [wordBits, width, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Nat.clog_le_iff_le_pow (by decide), Nat.two_mul, Nat.pow_add]
  have hb := Nat.le_pow_clog (b := 2) (by decide) (Fintype.card V + 1)
  refine le_trans ?_ (Nat.mul_le_mul hb hb)
  have hm : Fintype.card V * (D + 1) ≤ Fintype.card V * (Fintype.card V + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ h)
  rw [Nat.add_mul, Nat.one_mul]
  omega

open Classical in
def record (D : ℕ) (s t : Lab V) : Word V D :=
  if h : ∃ x, s x ≠ t x then some (h.choose, ⟨min D (t h.choose), by omega⟩) else none

theorem record_none (h : record D s t = none) : s = t := by
  unfold record at h
  split at h
  · contradiction
  · rename_i hn
    funext x
    by_contra hx
    exact hn ⟨x,hx⟩

theorem record_some (hb : Bounded D t) {e : V × Fin (D+1)}
    (h : record D s t = some e) : s e.1 ≠ t e.1 ∧ e.2.val = t e.1 := by
  unfold record at h
  split at h
  · rename_i hs
    cases Option.some.inj h
    exact ⟨hs.choose_spec, Nat.min_eq_right (hb _)⟩
  · contradiction

variable [DecidableEq V]

def write (s : Lab V) (e : V × Fin (D+1)) : Lab V :=
  fun x => if x = e.1 then e.2.val else s x

theorem write_lt {e : V × Fin (D+1)} (he : s e.1 ≠ t e.1) (hv : e.2.val = t e.1) :
    (changes (write s e) t).card < (changes s t).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    rw [mem_changes, write] at hx
    rw [mem_changes]
    split at hx
    · subst x; contradiction
    · exact hx
  · intro h
    have hx := mem_changes.mp (h (mem_changes.mpr he))
    simp [write, hv] at hx

/-- The receiver has no input to the choice of a record. -/
def broadcast (D : ℕ) : ℕ → Lab V → Protocol (Lab V) B (Lab V)
  | 0, s => done s
  | fuel+1, s => (send (record D s)).bind fun
    | none => done s
    | some e => broadcast D fuel (write s e)

theorem broadcast_spec (s t : Lab V) (b : B) (hb : Bounded D t)
    (fuel : ℕ) (hf : (changes s t).card < fuel) :
    (broadcast D fuel s).out t b = t ∧
    (broadcast D fuel s).cost t b ≤ ((changes s t).card + 1) * wordBits V D := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [broadcast, out_bind, cost_bind, out_send, cost_send]
    cases he : record D s t with
    | none =>
      simp only [out_done,cost_done,Nat.add_zero]
      exact ⟨record_none he, by rw [Nat.succ_mul]; exact Nat.le_add_left _ _⟩
    | some e =>
      obtain ⟨hne, hv⟩ := record_some hb he
      have hlt := write_lt (e := e) hne hv
      obtain ⟨ho,hc⟩ := ih (write s e) (by omega)
      refine ⟨ho, ?_⟩
      have hm := le_trans hc (Nat.mul_le_mul_right _ hlt)
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add_right hm _

def sendChanges (D : ℕ) (s : Lab V) : Protocol (Lab V) B (Lab V) :=
  broadcast D (Fintype.card V + 1) s

theorem sendChanges_spec (s t : Lab V) (b : B) (hb : Bounded D t) :
    (sendChanges D s).out t b = t ∧
    (sendChanges D s).cost t b ≤ ((changes s t).card + 1) * wordBits V D :=
  broadcast_spec s t b hb _ (Nat.lt_succ_of_le (Finset.card_le_univ _))

end
end ShortcutComm.Labels
