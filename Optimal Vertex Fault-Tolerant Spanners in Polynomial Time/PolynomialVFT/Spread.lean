import PolynomialVFT.Markers
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


def number (q m : ℕ) [NeZero q] : Fin (q^m) ≃ Word m q :=
  Equiv.ofBijective (digitCode (NeZero.pos q) (le_refl (q^m)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(digitCode (NeZero.pos q) (le_refl (q^m))).injective,by rw [Fintype.card_fin,words]⟩)

variable [Nonempty I]
def pick (idx : I ≃ Fin (Fintype.card I)) (w : Word m q) :=
  idx.symm ⟨((number q m).symm w).val % Fintype.card I,
    Nat.mod_lt _ Fintype.card_pos⟩

theorem spread (idx : I ≃ Fin (Fintype.card I)) (P : I → Prop) :
    count (fun w : Word m q => P (pick idx w)) ≤
      (q^m/Fintype.card I + 1)*count P := by
  let K := Fintype.card I
  let rank := (number q m).symm
  rw [count_def,count_def,← Fintype.card_fin (q^m/Fintype.card I+1),← card_univ,← card_product]
  apply card_le_card_of_injOn (fun w =>
    ((⟨(rank w).val/K,Nat.lt_succ_of_le (Nat.div_le_div_right (rank w).isLt.le)⟩ :
      Fin (q^m/K+1)),pick idx w))
  · exact fun _ hh => mem_product.mpr ⟨mem_univ _,mem_filter.mp hh |>.2 |>
      fun he => mem_filter.mpr ⟨mem_univ _,he⟩⟩
  intro x _ y _ he
  have h1 : (rank x).val/K = (rank y).val/K := congrArg Fin.val (Prod.mk.inj he).1
  have h2 : (rank x).val%K = (rank y).val%K :=
    congrArg Fin.val (idx.symm.injective (Prod.mk.inj he).2)
  apply rank.injective
  apply Fin.ext
  rw [← Nat.div_add_mod (rank x).val K,h1,h2,Nat.div_add_mod]

omit [NeZero q] in
theorem weighted {K M a b : ℕ} (hB : 1 ≤ B) (hm : 4*B*K ≤ M)
    (ha : (4*B)*q*a ≤ (4*B+1)*K) (hb : b ≤ (M/K+1)*a) :
    B*q*b ≤ (B+1)*M := by
  have h1 : 4*B*q*b ≤ (4*B+1)*(M+K) := by
    nlinarith only [Nat.mul_le_mul_left (4*B*q) hb,Nat.mul_le_mul_left (M/K+1) ha,
      Nat.mul_le_mul_left (4*B+1) (Nat.div_mul_le_self M K)]
  nlinarith only [h1,hm,Nat.le_mul_of_pos_left K hB,Nat.zero_le M]

theorem marked_family (rank : V ≃ Fin (Fintype.card V)) (h : Word m q → V → ZMod q)
    (hq : 1 < q) (hc : ∀ w, Base rank B (h w))
    (hl : Local rank h) (ha : active rank h m B) (hn : m*q < Fintype.card V)
    {M : ℕ} (hM : q^m*q ≤ M) :
    Family rank q B M := by
  exact ⟨_,_,mark rank h,Fintype.card_pos,by rwa [Fintype.card_prod,words,ZMod.card],
    recover rank h hn,marker_good rank h hl ha,local_bound (local_mark rank h hl),
    fun j => mark_quick rank h (Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hq m).trans
      ((Nat.le_mul_of_pos_right _ (NeZero.pos q)).trans hM))) j (hc j.1)⟩

theorem small_range (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < q)
    (hn : 0 < Fintype.card V) (hb : 1 ≤ B) (idx : I ≃ Fin (Fintype.card I))
    (h : I → V → ZMod q) (hl : Local rank h) (hg : Good h (4*B))
    (hc : ∀ i, Base rank B (h i))
    {M : ℕ} (hM : 4*B*Fintype.card I*q^2 ≤ M) :
    Family rank q B M := by
  let K := Fintype.card I
  let t := Nat.log q (4*B*K) + 1
  have hk : 0 < K := Fintype.card_pos
  have ht : 4*B*K ≤ q^t := (Nat.lt_pow_succ_log_self hq _).le
  have hu : q^t*q ≤ M := by
    unfold t
    rw [pow_succ,mul_assoc,← pow_two]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self q (by positivity))).trans hM
  by_cases hn' : t*q < Fintype.card V
  · let g := fun w : Word t q => h (pick idx w)
    apply marked_family rank g hq (fun w => hc (pick idx w)) (fun w => hl (pick idx w)) _ hn' hu
    intro x y he _ _
    rw [words]
    exact weighted hb ht (hg x y he) (spread idx (fun i => h i x = h i y))
  · let d := (Fintype.card V-1)/q
    have hd : d*q < Fintype.card V := (Nat.div_mul_le_self _ _).trans_lt (by omega)
    have hd' : d ≤ t := Nat.le_of_mul_le_mul_right (hd.le.trans (le_of_not_gt hn')) (by omega)
    let g := fun (_ : Word d q) (x : V) => ((rank x).val : ZMod q)
    refine marked_family rank g hq (fun _ => simple rank B) (fun _ _ _ => low_eq rank) ?_ hd
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd')).trans hu)
    intro x y he hx hy
    have hm (z : V) : (rank z).val/q ≤ d := Nat.div_le_div_right
      (by have := (rank z).isLt; omega)
    have hxy := le_antisymm ((hm x).trans hy) ((hm y).trans hx)
    have hv (w : Word d q) : g w x ≠ g w y := fun e => he (low_eq rank hxy e)
    simp [count,hv]
end Separate
end PolynomialVFT
