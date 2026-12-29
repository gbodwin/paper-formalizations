import Directed.Cover
namespace Directed.Witness
open Finset
variable {V J K : Type} [Fintype V] [Fintype J] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} {ε B T ρ F : K} {pair : J → V × V}
    {U : Finset V} {w : J → V → K} {h r D : ℕ}

structure Settings (n h r D : ℕ) (ε T ρ F : K) : Prop where
  eps : 0 < ε
  scale : 0 < ρ
  fee : 0 < F
  small : T + ε ≤ 1/4
  length : (3:K)*h*(T+ε) ≤ 1/2
  hn : n ≤ 2^D
  hh : 0 < h
  hd : h ≤ 2^D
  hr : 0 < r
  hrh : r ≤ h
  balance : (n:K) * (r:K)^2 ≤ 4 * (h:K)^3
  identity : F*(h*r*ε^2) = 96*T*n*(D+1:K)*ρ

variable (cfg : Settings (Fintype.card V) h r D ε T ρ F)
include cfg
theorem epoch (valid : Valid G pair U w B) (hb : 0 ≤ B)
    (hT : B ≤ T) (hw : 0 < mass U w) :
    ∃ A ⊆ U, ((U \ A).card:K) ≤ 8*(D+1:K)*F ∧
      ∃ u, Valid G pair A u (4*B) ∧ ρ * mass A u ≤ mass U w := by
  have hf := cfg.fee
  have he := cfg.eps
  have hh := cfg.hh
  have hr := cfg.hr
  have hρ := cfg.scale
  let M := mass U w / F
  have hm : 0 < M := div_pos hw hf
  have hm' : M*F = mass U w := div_mul_cancel₀ _ hf.ne'
  choose d hd using fun j => label_exists (valid.nn j) (valid.far j)
  obtain ⟨A,ha,hc,hs⟩ := prune valid hd hw hm cfg.hn
  have va : Valid G pair A w B := ⟨valid.nn,fun i x hx => valid.cap i x (ha hx),valid.far⟩
  obtain ⟨u,vu,hu⟩ := renew va hd hs hm.le he hb ((add_le_add_left hT ε).trans cfg.small)
    (le_trans (by gcongr) cfg.length) hh cfg.hd hr cfg.hrh cfg.balance
  refine ⟨A,ha,?_,u,vu,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    rw [← hm'] at hc
    linarith only [hc]
  · apply le_of_mul_le_mul_right _ (show 0 < (h:K)*r*ε^2 by positivity)
    rw [← hm',mul_assoc M F,cfg.identity]
    have hl : 96*B*Fintype.card V*(D+1:K)*M ≤ 96*T*Fintype.card V*(D+1:K)*M := by gcongr
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hl) hρ.le]

theorem epochs (k : ℕ) (valid : Valid G pair U w B) (hb : 0 ≤ B)
    (hT : 4^k*B ≤ T) (hw : mass U w < ρ^k) :
    ∃ A ⊆ U, ((U \ A).card:K) ≤ k*(8*(D+1:K)*F) ∧
      ∀ i, ¬ Can G A (pair i).1 (pair i).2 := by
  induction k generalizing U B w with
  | zero =>
    rw [pow_zero] at hw
    refine ⟨U,Subset.rfl,by simp,?_⟩
    intro i h
    exact hw.not_ge ((valid.far _ _ h).trans
      (single_le_sum (f := fun j => ∑ x ∈ U, w j x)
        (fun j _ => sum_nonneg (fun x _ => valid.nn j x)) (mem_univ i)))
  | succ k ih =>
    have hf := cfg.fee
    have hρ := cfg.scale
    rw [pow_succ,mul_assoc] at hT
    have h1 : B ≤ T := le_trans (by linarith) (le_trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:K) ≤ 4) (n := k))) hT)
    have good : ∃ A ⊆ U, ((U \ A).card:K) ≤ 8*(D+1:K)*F ∧
        ∃ u, Valid G pair A u (4*B) ∧ ρ * mass A u < ρ^(k+1) := by
      by_cases h : 0 < mass U w
      · obtain ⟨A,ha,hc,u,hu,he⟩ := epoch cfg valid hb h1 h
        exact ⟨A,ha,hc,u,hu,he.trans_lt hw⟩
      exact ⟨U,Subset.rfl,by simp; positivity,w,
        ⟨valid.nn,fun i x hx => (valid.cap i x hx).trans (by linarith),valid.far⟩,
        lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hρ.le (le_of_not_gt h)) (by positivity)⟩
    obtain ⟨A,ha,hc,u,hu,he⟩ := good
    rw [pow_succ'] at he
    obtain ⟨Z,hz,hb',hx⟩ := ih hu (by positivity) hT (lt_of_mul_lt_mul_left he hρ.le)
    have hs : U \ Z ⊆ (U \ A) ∪ (A \ Z) := by intro x; simp; tauto
    refine ⟨Z,hz.trans ha,?_,hx⟩
    rw [Nat.cast_succ]
    calc
      _ ≤ (((U \ A).card:K)+(A \ Z).card) := by
        exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
      _ ≤ _ := by linarith only [hc,hb']
end Directed.Witness
