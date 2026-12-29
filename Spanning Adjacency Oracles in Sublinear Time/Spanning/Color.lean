import Spanning.Tail

/-! Finite independent center selection. Each vertex draws one of D colors.
A given set of colors denotes failure. -/
namespace Spanning.Color
open Finset
variable {V A : Type} [DecidableEq V] [Fintype V] [DecidableEq A]

def words (V : Type) [Fintype V] [DecidableEq V] (E : Finset A) : Finset (V → A) :=
  Fintype.piFinset fun _ => E

def omitAll (E F : Finset A) (S : Finset V) : Finset (V → A) :=
  Fintype.piFinset fun v => if v ∈ S then F else E

omit [DecidableEq A] in
theorem count (E F : Finset A) (S : Finset V) :
    (omitAll E F S).card = F.card^S.card * E.card^(Fintype.card V - S.card) := by
  unfold omitAll
  rw [Fintype.card_piFinset,← prod_mul_prod_compl S]
  have a : (∏ v ∈ S, (if v ∈ S then F else E).card) = F.card^S.card := by
    rw [prod_congr (s₂ := S) (g := fun _ => F.card) rfl (by intro v h; simp [h])]
    simp
  have b : (∏ v ∈ Sᶜ, (if v ∈ S then F else E).card) = E.card^(Fintype.card V - S.card) := by
    rw [prod_congr (s₂ := Sᶜ) (g := fun _ => E.card) rfl
      (by intro v h; simp [mem_compl.mp h])]
    have cc : Sᶜ.card = Fintype.card V - S.card := by
      change (univ \ S).card = _
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
    simp [cc]
  rw [a,b]

theorem power_bound {m D s j : ℕ} (p : 0 < m) (q : 0 < j) (enough : D*j ≤ m*s) :
    2^j * (D-s)^m ≤ D^m := by
  by_cases le : D ≤ s
  · simp [Nat.sub_eq_zero_of_le le,zero_pow p.ne']
  let d := m/j
  have upper : m < (d+1)*j := by
    rw [← Nat.div_lt_iff_lt_mul q]
    exact Nat.lt_succ_self d
  have v : D ≤ (d+1)*s := by
    apply Nat.le_of_mul_le_mul_right _ q
    rw [Nat.mul_right_comm (d+1) s j]
    exact enough.trans (Nat.mul_le_mul_right s upper.le)
  have t : D-s ≤ d*s := by rw [Nat.succ_mul] at v; omega
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at t; omega)
  have a := amplify_misses dp t j
  rw [Nat.sub_add_cancel (by omega : s ≤ D)] at a
  have u : d*j ≤ m := Nat.div_mul_le_self _ _
  calc
    _ = 2^j * (D-s)^(d*j) * (D-s)^(m-d*j) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le u]
    _ ≤ D^(d*j) * D^(m-d*j) := Nat.mul_le_mul a (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le u]

omit [DecidableEq A] in
theorem one {E F : Finset A} {S : Finset V} {j : ℕ}
    (sub : F ⊆ E) (live : S.Nonempty) (jp : 0 < j)
    (high : E.card*j ≤ S.card*(E.card-F.card)) :
    2^j * (omitAll E F S).card ≤ (words V E).card := by
  have b := power_bound (card_pos.mpr live) jp high
  rw [Nat.sub_sub_self (card_le_card sub)] at b
  rw [count,← mul_assoc,words,Fintype.card_piFinset]
  apply le_trans (Nat.mul_le_mul_right _ b)
  simp [← pow_add,Nat.add_sub_of_le (card_le_univ S)]

theorem all_vertices {E F : Finset A} {j : ℕ} (sub : F ⊆ E) (jp : 0 < j)
    (targets : Finset V) (hood : V → Finset V)
    (live : ∀ v ∈ targets, (hood v).Nonempty)
    (high : ∀ v ∈ targets, E.card*j ≤ (hood v).card*(E.card-F.card)) :
    2^j * (targets.biUnion (fun v => omitAll E F (hood v))).card ≤
      targets.card * (words V E).card :=
  finite_union _ _ (fun v h => one sub (live v h) jp (high v h))

end Spanning.Color
