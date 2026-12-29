import VFTEmulators.PolicyScreen
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

open Thin
local notation "N" => Fintype.card V
local notation "Ω" => Coins V d

theorem nsmall (n : ℕ) : n+1 ≤ 2^L n :=
  (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (logbig n).le

omit [DecidableEq V] in
theorem codeSize (m : ℕ) (hf : 0 < f) :
    Fintype.card (Code V f m) ≤ 2^(16*m) := by
  have h : Fintype.card (Sym2 V) ≤ N*N := by simpa using Dual.graph_order (univ : Graph V)
  have a : Fintype.card (Option (Sym2 V)) ≤ 2^(L N * 2) := by
    rw [Fintype.card_option,pow_mul]
    exact le_trans (by nlinarith : Fintype.card (Sym2 V)+1 ≤ (N+1)^2)
      (Nat.pow_le_pow_left (nsmall _) _)
  have b : Fintype.card (Option (Test V f)) ≤ 2^(L N * (2+f)) := by
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_option,mul_add,pow_add]
    rw [Fintype.card_option] at a
    have h' := Nat.pow_le_pow_left (nsmall N) f
    have p : 0 < (N+1)^f := by positivity
    rw [pow_mul _ (L N) f]
    exact le_trans (by nlinarith : Fintype.card (Sym2 V)*(N+1)^f+1 ≤
      (Fintype.card (Sym2 V)+1)*(N+1)^f) (Nat.mul_le_mul a h')
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)).trans
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  calc
    _ ≤ L N*2*(2*len m (K N) (L N)) + L N*(3*f)*len m (f*K N) (L N) := by
      gcongr;omega
    _ = 8*(m/K N*K N)+6*(m/(f*K N)*(f*K N)) := by unfold len K; ring
    _ ≤ _ := by have := Nat.div_mul_le_self m (K N); have := Nat.div_mul_le_self m (f*K N); omega

def trouble (d m : ℕ) :=
  univ.biUnion fun b : Code V f m => Bet.misses (X.marked f b (d := d)) (16*m+2*L N)

theorem rare (m : ℕ) (hf : 0 < f) (hd : 0 < d) :
    2^(2*L N) * (X.trouble f d m).card ≤ Fintype.card Ω := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(16*m) by positivity)
  rw [← mul_assoc,← pow_add]
  unfold trouble
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [Finset.mul_sum]
  have a := sum_le_sum (s := univ) (fun (b : Code V f m) _ => Bet.low
    (X.known f b (d := d)) (by positivity) (16*m+2*L N))
  rw [sum_const,card_univ,Nat.nsmul_eq_mul] at a
  exact a.trans (Nat.mul_le_mul_right _ (codeSize f m hf))

def unionBad (d : ℕ) :=
  (range (N*N+1)).biUnion (X.trouble f d)

theorem few (hf : 0 < f) (hd : 0 < d) :
    2^L N * (X.unionBad f d).card ≤ Fintype.card Ω := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^L N by positivity)
  rw [← mul_assoc,← pow_add,← two_mul]
  unfold unionBad
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [Finset.mul_sum]
  have a := sum_le_sum (s := range (N*N+1)) (fun m _ => X.rare f m hf hd)
  rw [sum_const,card_range,Nat.nsmul_eq_mul] at a
  refine a.trans (Nat.mul_le_mul_right _ ?_)
  apply le_trans _ (logbig N).le
  exact le_trans (by nlinarith : N*N+1 ≤ (N+1)^2)
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem total_cap (hf : 0 < f) (ok : c ∉ X.unionBad f d) :
    (X.trials f c).card ≤ d^2*(16*(X.S f c).card + 2*L N) + N^2*quota N f := by
  obtain ⟨b,miss,cover⟩ := X.certificate f c hf
  apply (X.leftOver f c b cover).trans
  apply Nat.add_le_add_right
  apply le_of_not_gt
  intro high
  apply ok
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Dual.graph_order (X.S f c))),
    mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,high.le,miss⟩⟩⟩

end
end VFTEmulators.Policy.Input
