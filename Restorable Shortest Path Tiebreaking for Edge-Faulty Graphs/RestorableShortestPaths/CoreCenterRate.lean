import RestorableShortestPaths.CoreTheorem8

/-!
# The center rate for the three distributed spanners

Write b = 1, 2 or 8. Put r = ceil(n^(1/(b+1))). Each vertex independently
enters the center set with probability 1/d, where r^b < d ≤ 2r^b is a
power of two. An exponential moment bounds the number of centers by a
constant multiple of r with inverse-polynomial failure probability.
The rate has no logarithmic penalty.
-/

namespace RestorableShortestPaths.Distributed

namespace Truncated

open scoped Classical

theorem Usually.inter {α : Type} [Fintype α] {n c : Nat} {P Q : α → Prop}
    (hn : 2 ≤ n) (hp : Usually n (c+1) P) (hq : Usually n (c+1) Q) :
    Usually n c (fun x => P x ∧ Q x) := by
  let failure (R : α → Prop) := Finset.univ.filter (fun x => ¬ R x)
  have hsub : failure (fun x => P x ∧ Q x) ⊆ failure P ∪ failure Q := by
    intro x hx
    by_contra hh
    simp only [failure,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at hx hh
    exact hx ⟨by tauto,by tauto⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  rw [Nat.mul_assoc,← Nat.pow_succ]
  apply (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact (Nat.add_le_add hp hq).trans
    ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hn))

theorem Usually.of_exception {α : Type} [Fintype α] {n c : Nat} {P : α → Prop}
    (E : Finset α) (hb : E.card*n^c ≤ Fintype.card α)
    (he : ∀ x, ¬ P x → x ∈ E) : Usually n c P := by
  apply Nat.le_trans _ hb
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  exact fun x hx => he _ (Finset.mem_filter.mp hx).2

end Truncated

namespace Additive

open Truncated Sample

variable {n b c f r d : Nat}

def scale (n b : Nat) := root n 1 (b+1)
def rate (n b : Nat) := denom ((scale n b)^b) 1
def coeff (b c : Nat) := 3*((b+1)*(c+3))
def quota (n b c : Nat) := min n (coeff b c * scale n b)
def coverLog (n c : Nat) := blocks n (c+3)
abbrev Coin (n b : Nat) := Mask n (rate n b)

theorem scaled (hn : 2 ≤ n) (b : Nat) : Scale n 1 (b+1) (scale n b) :=
  root_spec (by decide) (by omega) (Nat.succ_pos _)

theorem scale_bound (hn : 2 ≤ n) (b : Nat) : n ≤ (scale n b)^(b+1) := by
  simpa only [Nat.one_mul] using (scaled hn b).lower

theorem scale_pos (hn : 2 ≤ n) (b : Nat) : 0 < scale n b := (scaled hn b).pos

theorem rate_bound (hn : 2 ≤ n) (b : Nat) :
    2 ≤ rate n b ∧ (scale n b)^b ≤ rate n b ∧ rate n b ≤ 2*(scale n b)^b := by
  simpa only [Nat.mul_one,rate] using denom_range (Nat.pow_pos (n := b) (scale_pos hn b)) (by decide : 0 < 1)

theorem quota_bound (hn : 2 ≤ n) (b c : Nat) :
    0 < quota n b c ∧ quota n b c ≤ n ∧ quota n b c ≤ coeff b c * scale n b :=
  ⟨lt_min (by omega) (Nat.mul_pos (by unfold coeff;positivity) (scale_pos hn b)),
    min_le_left ..,min_le_right ..⟩

theorem coverLog_pos (n c : Nat) : 0 < coverLog n c := by unfold coverLog blocks;positivity

theorem center_upper (hd : 0 < d) (hl : n ≤ d*r) (hc : n^c ≤ 2^r) :
    Usually n c (fun a : Mask n d => (centers a).card ≤ min n (3*r)) := by
  let A := fun _ : Fin n => ({⟨0,hd⟩} : Finset (Fin d))
  have he (a : Mask n d) : Schedule.hit A a = centers a := by
    ext x
    simp [Schedule.hit,A,Fin.ext_iff]
  have hle : (∑ i, (A i).card) ≤ d*r := by simpa [A] using hl
  have hh := Schedule.independent_delay_tail A hd r hle
  apply Usually.of_exception (Schedule.excess A (3*r))
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hc).trans hh
  intro a hg
  have hmax : (centers a).card ≤ n := by simpa using (centers a).card_le_univ
  have hlt : 3*r < (centers a).card := Nat.lt_of_not_ge
    (fun h => hg (le_min hmax h))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact hlt.le⟩

theorem few_centers (hn : 2 ≤ n) (b c : Nat) :
    Usually n (c+3) (fun a : Coin n b => (centers a).card ≤ quota n b c) := by
  let r := scale n b
  let k := ((b+1)*(c+3))*r
  obtain ⟨hd,hl,_⟩ := rate_bound hn b
  have h₁ : n ≤ rate n b*k := by
    have hle : r ≤ k := Nat.le_mul_of_pos_left _ (by positivity)
    apply (scale_bound hn b).trans
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul hl hle
  have h₂ : n^(c+3) ≤ 2^k := by
    calc
      _ ≤ (r^(b+1))^(c+3) := Nat.pow_le_pow_left (scale_bound hn b) _
      _ ≤ ((2^r)^(b+1))^(c+3) := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul];unfold k;ring
  have he : quota n b c = min n (3*k) := by unfold quota k coeff r;rw [Nat.mul_assoc 3]
  simp only [he]
  exact center_upper (by omega) h₁ h₂

end Additive
end RestorableShortestPaths.Distributed
