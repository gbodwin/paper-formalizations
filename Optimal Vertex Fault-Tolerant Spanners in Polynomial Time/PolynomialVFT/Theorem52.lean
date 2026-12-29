import PolynomialVFT.Instantiate
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

open Polynomial

/-- The full chunk domain, with d higher chunks and one low chunk. -/
def fieldHash {K : Type} [Field K] {d : ℕ} (a : K) (x : (Fin d → K) × K) :=
  a * (message x.1).eval a + x.2

theorem theorem52 (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (∀ x y : (Fin d → K) × K, x ≠ y →
      count (fun a => fieldHash a x = fieldHash a y) ≤ d) ∧
    (∀ a y : K, count (fun x : (Fin d → K) × K => fieldHash a x = y)
      = Fintype.card K ^ d) := by
  let P := fun x : (Fin d → K) × K => X*message x.1 + C x.2
  have inj : Function.Injective P := by
    intro x y h
    unfold P at h
    have h0 := congrArg (fun z : K[X] => z.coeff 0) h
    simp only [coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add] at h0
    rw [h0] at h
    exact Prod.ext (distinct (mul_left_cancel₀ X_ne_zero (add_right_cancel h))) h0
  have deg (x) : (P x).natDegree ≤ d := by
    unfold P
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [show X * message x.1 =
          ∑ j : Fin d, X * monomial j.val (x.1 j) by rw [message,Finset.mul_sum]]
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      exact (Nat.add_le_add_left (natDegree_monomial_le _) _).trans (by omega)
    · simp
  constructor
  · intro x y h
    apply le_trans _ ((natDegree_sub_le _ _).trans (max_le (deg x) (deg y)))
    apply card_le_degree_of_subset_roots
    intro a ha
    apply (mem_roots (sub_ne_zero.mpr (inj.ne h))).mpr
    simpa [P,IsRoot.def,sub_eq_zero,fieldHash] using (mem_filter.mp ha).2
  · intro a y
    rw [count_prod]
    have ht (z : Fin d → K) : count (fun b => fieldHash a (z,b) = y) = 1 := by
      have he : (fun b => fieldHash a (z,b) = y) = (fun b => b = y-a*(message z).eval a) := by
        funext b
        apply propext
        rw [eq_sub_iff_add_eq,add_comm b]
        rfl
      rw [he]
      unfold count
      rw [show univ.filter (fun b => b = y-a*(message z).eval a) = {y-a*(message z).eval a} by ext; simp,card_singleton]
    simp_rw [ht]
    simp

variable [Fintype V] {p d : ℕ} [Fact p.Prime]

def rankedHash (rank : V ≃ Fin (Fintype.card V)) (a : ZMod p) (x : V) (d : ℕ) :=
  (message (digits p d (rank x).val)).eval a

omit [DecidableEq V] in
theorem ranked_sparse (rank : V ≃ Fin (Fintype.card V)) (f : ℕ)
    (h : 4*f*d ≤ p) (hn : Fintype.card V ≤ p^d) :
    Sparse (fun (a : ZMod p) x => rankedHash rank a x d) f := by
  let code := rank.toEmbedding.trans (digitCode (NeZero.pos p) hn)
  exact sparse_chunk code f (by rw [ZMod.card]; exact h)

omit [DecidableEq V] in
theorem ranked_balance (rank : V ≃ Fin (Fintype.card V)) (f : ℕ)
    (hf : f ≤ p) (hn : f ≤ Fintype.card V) (hd : 1 ≤ d) :
    Balanced (fun (a : ZMod p) x => rankedHash rank a x d) f := by
  let g : ZMod p → Groups V p → ZMod p :=
    fun a z => (message (digits p (d-1) z.val)).eval a * a
  have he (a : ZMod p) (x) :
      rankedHash rank a x d = g a (blocks rank p x).1 + (blocks rank p x).2 := by
    unfold rankedHash g
    rw [← horner_eval,← horner_eval]
    have hh : d = d-1+1 := by omega
    conv => lhs; rw [hh,horner]
    dsimp only
    rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_mod,Nat.cast_mul,
      ZMod.natCast_zmod_val,add_comm]
    rfl
  simp_rw [he]
  exact balanced_offset (blocks rank p) g f (group_bound hn hf)

theorem deterministic_from_52 (G : SimpleGraph V) (rank : V ≃ Fin (Fintype.card V))
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hd : 1 ≤ D) (hpoly : Fintype.card V ≤ f^D) :
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
      let h := fun (a : ZMod p) x => rankedHash rank a x D
      p = (search (4*f*D)).1 ∧ 4*f*D < p ∧ p ≤ 8*D*f ∧ package G w k f (2*D) (8*D*f) h ∧
      ∀ a x, horner p a.val D (rank x).val = ((h a x).val,5*D)) := by
  by_cases hg : Dense G f
  · obtain ⟨p,hp,hl,hu,ep⟩ := prime_choice (4*f*D) (by positivity)
    have : Fact p.Prime := ⟨hp⟩
    have hfp : f ≤ p := by nlinarith
    have hs := ranked_sparse rank f hl.le (hpoly.trans (Nat.pow_le_pow_left hfp _))
    have hb := ranked_balance rank f hfp hg.1 hd
    have ht : Fintype.card (ZMod p) ≤ 8*D*f := by rw [ZMod.card]; nlinarith
    have ho := assembled G w hw k f (2*D) hk hf hg.1 _ hb hs (by rw [ZMod.card]; nlinarith)
    exact .inr ⟨hg,p,hp,ep,hl,by nlinarith,package_of hg hk hf ht ho,fun a x =>
      Prod.ext (horner_val a D (rank x).val) (horner_ops _ _ _ _)⟩
  · exact .inl ⟨hg,sparse_case G w hw hk hg⟩
end PolynomialVFT
