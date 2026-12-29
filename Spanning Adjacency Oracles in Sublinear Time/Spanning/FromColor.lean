import Spanning.General

namespace Spanning.Color
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]

noncomputable def label (G : Graph V) (F : Finset ℕ) (w : V → ℕ) (v : V) :=
  (assign G F w v).getD v

theorem spoke (G : Graph V) (F : Finset ℕ) (w : V → ℕ) : Covered G (label G F w) := by
  intro v
  unfold label
  cases h : assign G F w v with
  | none => exact Or.inl rfl
  | some x =>
    rw [assign] at h
    split at h
    · exact .inl (Option.some.inj h)
    · exact .inr (pick_some h).2

noncomputable def table (G : Graph V) (m : Mode) (F : Finset ℕ) (w : V → ℕ)
    (samples : List (V × V)) (ok : ∀ e ∈ samples, Link G e.1 e.2) : Table G m where
  c := label G F w
  assigned := fun v => (assign G F w v).isSome
  covered := spoke G F w
  data := build G m (label G F w) samples
  ok := build_ok _ _ _ _ ok

def deg (G : Graph V) (v : V) := (univ.filter fun w => Link G v w).card

theorem deg_le (G : Graph V) (v : V) : deg G v ≤ (hood G v).card :=
  card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp h).2⟩

def Covers (G : Graph V) (ell : I → ℕ) (low : ℕ) :=
  ∀ e ∈ G, let d := min (deg G e.1) (deg G e.2); low ≤ d → ∃ i, ell i ≤ d ∧ d < 2*ell i

noncomputable def answer (G : Graph V) (m : Mode) (ell : I → ℕ) (low s : ℕ)
    (u : I → V → ℕ) (es : I → List (V × V))
    (ok : ∀ i, ∀ e ∈ es i, Link G e.1 e.2) :=
  Table.unionGraph (fun i => table G m (range (ell i-s)) (u i) (es i) (ok i)) (deg G) ell low

/-- Matching-scale reduction for arbitrary oriented streams, which can
depend on the color outcomes. -/
theorem good_stretch (G : Graph V) (m : Mode) (ell : I → ℕ) (low s : ℕ)
    (cover : Covers G ell low)
    (u : I → V → ℕ)
    (legal : u ∈ Fintype.piFinset (fun i => words V (range (ell i))))
    (good : u ∉ failure G ell s)
    (es : I → List (V × V)) (ok : ∀ i, ∀ e ∈ es i, Link G e.1 e.2) :
    Spanner G (answer G m ell low s u es ok) m.stretch := by
  apply Table.stretch _ _ _ _ cover
  intro i v high
  have h := outside legal good i (high.trans (deg_le G v))
  change (assign G (range (ell i-s)) (u i) v).isSome = true
  cases z : assign G (range (ell i-s)) (u i) v with
  | some x => rfl
  | none => exact False.elim (h z)

def scales (n low : ℕ) (i : Fin (Nat.clog 2 n + 1)) := 2^i.val * low

theorem dyadic (G : Graph V) (low : ℕ) (pos : 0 < low) :
    Covers G (scales (Fintype.card V) low) low := by
  intro e _
  dsimp only
  let d := min (deg G e.1) (deg G e.2)
  intro h
  change low ≤ d at h
  have dn : d ≤ Fintype.card V := (min_le_left _ _).trans (card_le_univ _)
  let b := Nat.log 2 (d/low)
  have p : 0 < d/low := (Nat.le_div_iff_mul_le pos).mpr (by simpa using h)
  have lo : 2^b * low ≤ d :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self _ p.ne')
  have hi : d < 2^(b+1) * low :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have lt : b < Nat.clog 2 (Fintype.card V)+1 := by
    have z := (Nat.div_le_self d low).trans dn
    exact Nat.lt_succ_of_le ((Nat.log_mono_right z).trans (Nat.log_le_clog _ _))
  refine ⟨⟨b,lt⟩,lo,?_⟩
  rw [pow_succ',Nat.mul_assoc] at hi
  exact hi

open Classical in
/-- Lemmas 4.3 and 5.5. The bad event allows the adversary to choose all
oriented sample streams after seeing every center selection. -/
theorem stretch_tail (G : Graph V) (m : Mode) (ell : I → ℕ) (low s : ℕ)
    (cover : Covers G ell low) (pos : 0 < s) :
    let E := Fintype.piFinset (fun i => words V (range (ell i)))
    2^s * (E.filter fun u => ∃ es ok,
      ¬ Spanner G (answer G m ell low s u es ok) m.stretch).card ≤
      Fintype.card I * (Fintype.card V * E.card) := by
  intro E
  apply le_trans _ (all_scales G ell pos)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u h
  obtain ⟨legal,es,ok,bad⟩ := mem_filter.mp h
  by_contra clean
  exact bad (good_stretch G m ell low s cover u legal clean es ok)

end Spanning.Color
