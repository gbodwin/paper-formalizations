import VFTEmulators.ScanCounter
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

section
variable {I X Y : Type} [Fintype X] [Fintype Y] {D : ℕ} {a : I → ℕ}
def cutCount (P : X → Prop) := (univ.filter P).card
def trialLaw (D : ℕ) (a : I → ℕ) (H : X → I → Prop) :=
  ∀ i (P : X → Prop), (∀ x y, (∀ j, j ≠ i → (H x j ↔ H y j)) → P x = P y) →
    D * cutCount (fun x => P x ∧ H x i) = a i * cutCount P
def pattern (H : X → I → Prop) (S B : Finset I) (x : X) :=
  ∀ j ∈ S, H x j ↔ j ∈ B
theorem splitCount (P Q : X → Prop) :
    cutCount (fun x => P x ∧ Q x) + cutCount (fun x => P x ∧ ¬Q x) = cutCount P := by
  have h := card_filter_add_card_filter_not (s := univ.filter P) Q
  simp only [filter_filter] at h;unfold cutCount;convert h using 2 <;> apply congrArg Finset.card <;> ext <;> simp
variable [DecidableEq I] {H : X → I → Prop} {K : Y → I → Prop}
theorem patternStep (law : trialLaw D a H) (B S : Finset I) {i : I} (new : i ∉ S) :
    D * cutCount (pattern H (insert i S) B) =
    (if i ∈ B then a i else D-a i) * cutCount (pattern H S B) := by
  have yes := law i (pattern H S B) (by
    intro x y e
    unfold pattern
    exact propext (forall_congr' fun j => forall_congr' fun m1 => by
      rw [e j (fun eq => new (eq ▸ m1))]))
  split_ifs with h
  · have q : pattern H (insert i S) B = fun x => pattern H S B x ∧ H x i := by
      funext x; simp [pattern,h,and_comm]
    rw [q];exact yes
  have q : pattern H (insert i S) B = fun x => pattern H S B x ∧ ¬H x i := by
    funext x;simp [pattern,h,and_comm]
  rw [q,Nat.sub_mul,← yes,← splitCount (pattern H S B) (fun x => H x i),mul_add]
  omega

theorem patternEq (pos : 0 < D) (l : trialLaw D a H) (r1 : trialLaw D a K)
    (B S : Finset I) :
    cutCount (pattern H S B) * Fintype.card Y = cutCount (pattern K S B) * Fintype.card X := by
  induction S using Finset.induction_on with
  | empty =>
    have zero {U : Type} (A : U → I → Prop) : pattern A ∅ B = fun _ => True := by funext x;simp [pattern]
    simp [zero,cutCount,mul_comm]
  | @insert i S g ih =>
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← mul_assoc,← mul_assoc,patternStep l B S g,patternStep r1 B S g,mul_assoc,ih,mul_assoc]
variable [Fintype I]
def flags (H : X → I → Prop) (x : X) := univ.filter (H x)
omit [Fintype X] [DecidableEq I] in
theorem atoms (H : X → I → Prop) (B : Finset I) :
    (fun x => flags H x = B) = pattern H univ B := by
  funext x
  apply propext
  simp [Finset.ext_iff,flags,pattern]
theorem sameLaw (pos : 0 < D) (l : trialLaw D a H) (r1 : trialLaw D a K)
    (P : Finset I → Prop) :
    cutCount (fun x => P (flags H x)) * Fintype.card Y =
      cutCount (fun x => P (flags K x)) * Fintype.card X := by
  have decomp {U : Type} [Fintype U] (L : U → I → Prop) :
      cutCount (fun x => P (flags L x)) =
      ∑ B ∈ univ.filter P, cutCount (pattern L univ B) := by
    have eq := sum_card_fiberwise_eq_card_filter (s := univ) (t := univ.filter P) (flags L)
    have f (B : Finset I) :
        (univ.filter (fun x => flags L x = B)).card = cutCount (pattern L univ B) := by
      rw [← atoms];unfold cutCount;apply congrArg Finset.card;ext;simp
    simp_rw [f] at eq
    simpa [cutCount] using eq.symm
  rw [decomp H,decomp K,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => patternEq pos l r1 .. 
end

end
end VFTEmulators.Gadget
