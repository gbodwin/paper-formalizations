import PolynomialVFT.Evaluate
import PolynomialVFT.Paper
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V]

def keyWidth (V : Type) [Fintype V] (B : ℕ) := 2*depth V + Nat.log 2 B + 7

omit [DecidableEq V] in
theorem key_width {p r q B : ℕ} (hq : q ≤ Fintype.card V)
    (hp : p ≤ 8*q*B*depth V) (hr : r ≤ 16*q*B*stages (depth V)) :
    p < 2^keyWidth V B ∧ r < 2^keyWidth V B := by
  have h1 : 1 ≤ depth V := by unfold depth; omega
  have hs : stages (depth V) ≤ 3*depth V := by
    unfold stages
    have := Nat.log_le_self 2 (depth V)
    omega
  have ha : 48*q*B*depth V < 2^keyWidth V B := by
    have hq' := hq.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    have hb := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
    have hl := (Nat.lt_two_pow_self (n := depth V)).le
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hq') hb) hl)
    change 48*2^depth V*2^(Nat.log 2 B+1)*2^depth V < _
    rw [show keyWidth V B = depth V + (Nat.log 2 B+1) + depth V + 6 by unfold keyWidth; omega]
    rw [pow_add 2 _ 6,pow_add 2 _ (depth V),pow_add 2 (depth V)]
    nlinarith only [show 0 < 2^depth V * 2^(Nat.log 2 B+1) * 2^depth V by positivity]
  exact ⟨hp.trans_lt ((show 8*q*B*depth V ≤ 48*q*B*depth V by
    nlinarith only [Nat.zero_le (q*B*depth V)]).trans_lt ha),
    hr.trans_lt ((show 16*q*B*stages (depth V) ≤ 48*q*B*depth V by
      nlinarith only [Nat.mul_le_mul_left (16*q*B) hs]).trans_lt ha)⟩

omit [DecidableEq V] [Fintype V] in
theorem at_two {I R : Type} [Fintype I] [Nonempty I] {f : ℕ} (hf : 1 ≤ f)
    (h : I → V → R) (hc : ∀ u v, u ≠ v →
       (count (fun j => h j u = h j v) : ℝ)/Fintype.card I ≤ 2/((8*f : ℕ) : ℝ)) :
    Sparse h f := by
  intro u v huv
  have hc' := (div_le_div_iff₀ (by positivity) (by positivity)).mp (hc u v huv)
  norm_cast at hc'
  nlinarith only [hc']

/-- Theorem 1.2 with the actual δ = 2, q = 8f instantiation of §5.1.
The code and partition are explicit relative to a numbering. -/
theorem deterministic_from_51 (G : SimpleGraph V) (rank : V ≃ Fin (Fintype.card V))
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    let _ : NeZero (8*f) := ⟨by omega⟩
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ ∃ (p r : ℕ) (hp : p.Prime) (hr : r.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : Fact r.Prime := ⟨hr⟩
      ∃ (hg : Fintype.card V/(8*f)+1 ≤ p^depth V) (ht : p ≤ r^stages (depth V)),
      let h := deltaHash (q := 8*f) rank (residueCode hr.pos ht) (digitCode hp.pos hg)
      p = (search (4*(8*f)*1*depth V)).1 ∧ r = (search (8*(8*f)*1*stages (depth V))).1 ∧
      package G w k f 2 (1048576*(8*f)^4*(depth V)^2) h ∧
      ∀ j x, (evaluateKey p r (8*f) (depth V) (stages (depth V)) j.1.val j.2.1.val
        j.2.2.1.val j.2.2.2.val (rank x).val).1 = (h j x).val) := by
  intro
  by_cases hd : Dense G f
  · obtain ⟨p,r,hp,hr,hg,ht,ep,er,_,_,hs,hc,hb,_⟩ := theorem51 rank 2 (by norm_num) (8*f)
    have : Fact p.Prime := ⟨hp⟩
    have : Fact r.Prime := ⟨hr⟩
    have hprec : precision 2 = 1 := by norm_num [precision]
    rw [hprec,one_pow,mul_one] at hs
    rw [hprec] at ep er
    refine .inr ⟨hd,p,r,hp,hr,hg,ht,ep,er,package_of hd hk hf hs ?_,fun j x => realize rank hg ht j x⟩
    apply assembled G w hw k f 2 hk hf hd.1
    · intro j y
      apply le_trans (Nat.mul_le_mul_left _ (hb j y))
      simpa [Groups] using group_bound (q := 8*f) hd.1 (by omega)
    · exact at_two hf _ hc
    · rw [ZMod.card]
  · exact .inl ⟨hd,sparse_case G w hw hk hd⟩
end PolynomialVFT
