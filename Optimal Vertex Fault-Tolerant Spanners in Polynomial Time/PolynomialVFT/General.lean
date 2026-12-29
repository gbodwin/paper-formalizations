import PolynomialVFT.Balance
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {p q d : ℕ} [Fact p.Prime] [NeZero q]
abbrev Seeds (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Compress polynomial evaluations using an affine map and a residue.
The last input coordinate makes every bucket small for every seed. -/
def compressed (code : Groups V q ↪ (Fin d → ZMod p)) (j : Seeds p) (x : V) : ZMod q :=
  shrink q (affine j.2 (chunkHash code j.1 (partition V q x).1)) + (partition V q x).2

omit [DecidableEq V] in
theorem compressed_sparse (code : Groups V q ↪ (Fin d → ZMod p)) (f : ℕ)
    (hp : 16*f*d ≤ p) (hd : 1 ≤ d) (hq : 16*f = q) :
    Sparse (compressed code) f := by
  intro u v huv
  let x := (partition V q u).1
  let y := (partition V q v).1
  let s := (partition V q u).2
  let t := (partition V q v).2
  by_cases he : x = y
  · have hst : s ≠ t := fun h => huv ((partition V q).injective (Prod.ext he h))
    have hne (j : Seeds p) : compressed code j u ≠ compressed code j v := by
      change shrink q (affine j.2 (chunkHash code j.1 x)) + s ≠
        shrink q (affine j.2 (chunkHash code j.1 y)) + t
      rw [he]
      exact fun h => hst (add_left_cancel h)
    simp [count,hne]
  let C := fun a => chunkHash code a x = chunkHash code a y
  have hc : count C ≤ d := collisions _ _ (code.injective.ne he)
  have point (a : ZMod p) : count (fun r => compressed code (a,r) u = compressed code (a,r) v)
      ≤ p * (p/q+1) + (if C a then p*p else 0) := by
    split
    · apply le_trans (card_le_univ _)
      simp [Fintype.card_prod,ZMod.card]
    · rw [add_zero]
      exact conditioned (chunkHash code a x) (chunkHash code a y) ‹¬ C a› s t
  rw [count_prod,Fintype.card_prod,Fintype.card_prod,ZMod.card]
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun a _ => point a))
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul]
  rw [count_def] at hc
  have hq' := Nat.mul_div_le p q
  rw [← hq] at hq'
  have h1 : 16*f ≤ p := le_trans (Nat.le_mul_of_pos_right _ hd) hp
  have hh : 4*f*(p/q+1+d) ≤ p := by rw [← hq]; nlinarith only [h1,hp,hq']
  nlinarith only [Nat.mul_le_mul_right (p*p) hh, Nat.mul_le_mul_left (4*f*p*p) hc]

def Final (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f D : ℕ)
    {I R : Type} [Fintype I] (h : I → V → R) [Fintype R] : Prop :=
  Balanced h f ∧ Sparse h f ∧ Fintype.card R ≤ 4*D*f ∧
  Result G (output G w (fast (bucketSets h) (2*k-1) (10*(2+2*D)))) w k f
    (2*(160*D^2*(10*(2+2*D)))*20^2)

theorem assembled {I R : Type} [Fintype I] [Fintype R] [Nonempty I] [Nonempty R]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : f ≤ Fintype.card V)
    (h : I → V → R) (hb : Balanced h f) (hc : Sparse h f) (hr : Fintype.card R ≤ 4*D*f) :
    Final G w k f D h := by
  refine ⟨hb,hc,hr,?_⟩
  rw [← uncap hb]
  exact deterministic G w hw k f D hk hf hn h hc hr

def depth (V : Type) [Fintype V] := Nat.log 2 (Fintype.card V) + 1

set_option maxHeartbeats 600000 in
/-- General deterministic guarantee, with at most (32 f (1+floor(log₂ n)))³
seeds. Field arithmetic and the fixed vertex labeling are mathematical. -/
theorem general (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) :
    let _ : NeZero (16*f) := ⟨by omega⟩
    ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
    ∃ code : Groups V (16*f) ↪ (Fin (depth V) → ZMod p),
      Fintype.card (Seeds p) ≤ (32*f*depth V)^3 ∧
      Final G w k f 4 (compressed code) := by
  intro
  have hd : 1 ≤ depth V := by unfold depth; omega
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (16*f*depth V) (by positivity)
  have : Fact p.Prime := ⟨hp⟩
  have hgroups : Fintype.card (Groups V (16*f)) ≤ Fintype.card (ZMod p)^depth V := by
    rw [Fintype.card_fin,ZMod.card]
    apply le_trans _ (Nat.pow_le_pow_left hp.two_le _)
    exact (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (Nat.lt_pow_succ_log_self (by decide) _)
  let code := encode (ZMod p) (depth V) hgroups
  refine ⟨p,hp,code,?_,?_⟩
  · simp only [Seeds,Fintype.card_prod,ZMod.card]
    rw [show p*(p*p) = p^3 by ring]
    exact Nat.pow_le_pow_left (by nlinarith) _
  · apply assembled G w hw k f 4 hk hf hn
    · exact balanced_offset (I := Seeds p) (partition V (16*f))
        (fun (j : Seeds p) z => shrink (16*f) (affine j.2 (chunkHash code j.1 z))) f
        (group_bound (q := 16*f) hn (by omega))
    · exact compressed_sparse code f hlo.le hd rfl
    · rw [ZMod.card]
end PolynomialVFT
