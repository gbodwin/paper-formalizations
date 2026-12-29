import GraphRegularity.Dynamic
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {r : ℕ}

omit [Fintype V] in
theorem split_tree (h : ℕ) (S : Finset V) (hp : 0 < S.card) (hu : S.card ≤ 2^h) :
    ∃ t, nodes t = S ∧ Valid t ∧ height t ≤ h := by
  induction h generalizing S with
  | zero =>
    rw [pow_zero] at hu
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact ⟨.leaf v,rfl,trivial,le_rfl⟩
  | succ h ih =>
    by_cases h1 : S.card ≤ 2^h
    · obtain ⟨t,ht,hv,hd⟩ := ih S hp h1
      exact ⟨t,ht,hv,hd.trans (Nat.le_succ _)⟩
    rw [pow_succ] at hu
    obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (le_of_not_ge h1)
    have hy := card_sdiff_of_subset hx
    obtain ⟨l,hl,vl,bl⟩ := ih X (hc.symm ▸ pow_pos (by decide) _) hc.le
    obtain ⟨s,hs,vs,bs⟩ := ih (S \ X) (by omega) (by omega)
    refine ⟨.fork l s,?_,⟨vl,vs,?_⟩,Nat.succ_le_succ (max_le bl bs)⟩
    · rw [nodes,hl,hs,union_sdiff_of_subset hx]
    · rw [hl,hs]
      exact disjoint_sdiff

theorem balanced [Nonempty V] :
    ∃ t : Tree V, nodes t = univ ∧ Valid t ∧ height t ≤ Nat.clog 2 (Fintype.card V) :=
  split_tree _ _ (by simp [Fintype.card_pos]) (by rw [card_univ]; exact Nat.le_pow_clog (by decide) _)

def cutOf (S : Finset V) : Cut V :=
  (fun i => decide (i ∈ S), fun i => decide (i ∉ S))

def score (A : Mat V) (S : Finset V) := rect A (cutOf S)

def g (d : V → ℝ) (C : Fin r → Cut V) (i : Fin r × Bool) (v : V) :=
  if (if i.2 then (C i.1).1 v else (C i.1).2 v) then d v else 0

def part (d : V → ℝ) (C : Fin r → Cut V) (S : Finset V) (i : Fin r × Bool) :=
  ∑ v ∈ S, g d C i v

omit [Fintype V] in
theorem g_bound {d : V → ℝ} (hd : ∀ v, 0 < d v) (C : Fin r → Cut V) (i v) :
    0 ≤ g d C i v ∧ g d C i v ≤ d v := by
  unfold g
  cases h : i.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp [(hd v).le]

theorem part_bound {d : V → ℝ} (hd : ∀ v, 0 < d v) (C : Fin r → Cut V) (S : Finset V) (i) :
    0 ≤ part d C S i ∧ part d C S i ≤ mass d :=
  ⟨sum_nonneg fun v _ => (g_bound hd C i v).1,
    (sum_le_sum fun v _ => (g_bound hd C i v).2).trans (sum_le_univ_sum_of_nonneg fun v => (hd v).le)⟩

theorem part_total {d : V → ℝ} (hd : ∀ v, 0 < d v) (C : Fin r → Cut V) (S : Finset V) (i) :
    0 ≤ part d C S i ∧ part d C S i ≤ part d C univ i :=
  ⟨(part_bound hd C S i).1, sum_le_univ_sum_of_nonneg fun v => (g_bound hd C i v).1⟩

theorem part_sum (d : V → ℝ) (C : Fin r → Cut V) (S : Finset V) (i) :
    part d C S i = ∑ v, if v ∈ S then g d C i v else 0 := by
  rw [← sum_filter]
  simp [part]

theorem score_eq (d : V → ℝ) (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0) (S : Finset V) :
    score (full d H) S = ∑ i, c i * (part d C S (i,true) * part d C Sᶜ (i,false)) := by
  let f (p : V × V) (i : Fin r) := c i *
    ((if p.1 ∈ S then g d C (i,true) p.1 else 0) *
     (if p.2 ∈ Sᶜ then g d C (i,false) p.2 else 0))
  calc
    _ = ∑ p, ∑ i, f p i := by
      apply sum_congr rfl
      intro p _
      rw [full,he,mul_sum]
      have hh (p' : Prop) [Decidable p'] (a : Fin r → ℝ) :
          (if p' then ∑ i, a i else 0) = ∑ i, if p' then a i else 0 := by
        by_cases h : p' <;> simp [h]
      rw [hh]
      apply sum_congr rfl
      intro i _
      by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;>
        cases u : (C i).1 p.1 <;> cases v : (C i).2 p.2 <;>
        simp [f,g,inside,cutOf,h1,h2,u,v]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type,part_sum,part_sum,sum_mul_sum]
      simp only [mul_sum,f]

theorem bilinear {D M N x y u v a τ b : ℝ}
    (hd : 0 ≤ D) (hb : 0 ≤ b)
    (hx : 0 ≤ x ∧ x ≤ M) (hv : 0 ≤ v ∧ v ≤ N)
    (hu : D * |x-u| ≤ b * M) (hy : D * |y-v| ≤ b * N)
    (ha : |a| * (M*N) ≤ τ) :
    D * |a * (x*y) - a * (u*v)| ≤ 2 * b * τ := by
  have hm := hx.1.trans hx.2
  have h1 := mul_le_mul hu hv.2 hv.1 (mul_nonneg hb hm)
  have h2 := mul_le_mul hy hx.2 hx.1 (mul_nonneg hb (hv.1.trans hv.2))
  have ht : D * |x*y-u*v| ≤ 2*b*(M*N) := by
    rw [show x*y-u*v = (x-u)*v + (y-v)*x by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hd).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1,abs_of_nonneg hx.1]
    linarith only [h1,h2]
  rw [← mul_sub,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg a),
    mul_le_mul_of_nonneg_left ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)]

end GraphRegularity.Dynamic
