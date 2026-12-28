import Expansion
import Scaling

namespace BH.Sample
open Real Finset

theorem trivial_short {V : Type} [Fintype V] (E : V → V → Prop) (D : ℕ)
    (hd : Fintype.card V ≤ D) : Shortcut E ∅ D := by
  classical
  refine ⟨by simp,?_⟩
  rintro u v ⟨m,pm⟩
  obtain ⟨l,p,nd,_⟩ := simple_free pm
  have len := (List.toFinset_card_of_nodup nd).ge.trans (card_le_univ _)
  exact ⟨_,len.trans hd,forget (fun e => Or.inl e.1) p⟩

theorem exists_worst (n p : ℕ) : ∃ D, Worst n p D :=
  ⟨n,fun _ _ h E => ⟨∅,by simp,trivial_short E n h⟩⟩

noncomputable def S (n p : ℕ) := by
  classical
  exact Nat.find (exists_worst n p)

theorem S_spec (n p : ℕ) : Worst n p (S n p) := by
  classical
  exact Nat.find_spec (exists_worst n p)

theorem S_min {n p D : ℕ} (h : Worst n p D) : S n p ≤ D := by
  classical
  exact Nat.find_min' (exists_worst n p) h

theorem S_pos {n : ℕ} (hn : 2 ≤ n) (p : ℕ) : 1 ≤ S n p := by
  obtain ⟨H,_,sol⟩ := S_spec n p (Fin 2) (by simpa using hn) (fun _ _ => True)
  obtain ⟨m,hm,pm⟩ := sol.2 0 1 ⟨1,.cons (v:=1) trivial (.nil _)⟩
  have eq {E : Fin 2 → Fin 2 → Prop} {u v} (a : Directed E u v 0) : u=v := by cases a; rfl
  by_contra! he
  have : m=0 := by omega
  subst m
  exact (by decide : (0 : Fin 2) ≠ 1) (eq pm)

theorem S_tiny {n : ℕ} (hn : n ≤ 1) (p : ℕ) : S n p = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply S_min
  intro V inst card E
  refine ⟨∅,by simp,by simp,?_⟩
  intro u v _
  rw [Fintype.card_le_one_iff.mp (card.trans hn) u v]
  exact ⟨0,le_rfl,.nil _⟩

theorem lemma13 (n p : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    (S n ⌊(p:ℝ)/x⌋₊:ℝ) ≤ x*(S n p:ℝ)*16*log n := by
  by_cases hsmall : n ≤ 1
  · rw [S_tiny hsmall,S_tiny hsmall]
    simp
  have hn : 2 ≤ n := by omega
  have hx' : 0 < x := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_nonneg hn'
  have hd : (1:ℝ) ≤ S n p := by exact_mod_cast S_pos hn p
  have hbase : 16*x*log n ≤ x*(S n p:ℝ)*16*log n := by
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hx'.le hlog)]
  by_cases big : 16*x*log n < n
  swap
  · have htriv : S n ⌊(p:ℝ)/x⌋₊ ≤ n :=
      S_min (fun _ _ h E => ⟨∅,by simp,trivial_short E n h⟩)
    exact le_trans (Nat.cast_le.mpr htriv) ((le_of_not_gt big).trans hbase)
  let L := chunk n x
  let k := ⌈x⌉₊
  let m := n/k
  have hk : 0 < k := Nat.ceil_pos.mpr hx'
  obtain ⟨hl,hm,hL⟩ := chunk_bound hn hx big
  change 1 ≤ L at hl
  change 2*(n:ℝ)*log n < (m:ℝ)*L at hm
  change 3*(L:ℝ) ≤ 16*x*log n at hL
  have W : Worst n ⌊(p:ℝ)/x⌋₊ ((S n p+2)*L) := by
    intro V inst card E
    let r := Fintype.card V
    by_cases htl : r ≤ L
    · exact ⟨∅,by simp,trivial_short E _ (htl.trans (Nat.le_mul_of_pos_left L (by omega)))⟩
    have hr : 0 < r := by omega
    have hnr : (r:ℝ) ≤ n := by exact_mod_cast card
    have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
    have h₀ : 2*(r:ℝ)*log r < (m:ℝ)*L := by
      apply lt_of_le_of_lt _ hm
      apply mul_le_mul _ (log_le_log hr₀ hnr) (log_nonneg (by exact_mod_cast hr)) (by positivity)
      linarith
    obtain ⟨T,ht,anc⟩ := get_anchors E L m (exp_hit hr (by omega) h₀)
    obtain ⟨K,hK,sol⟩ := copy_bound (S_spec n p) hk T (by rw [Fintype.card_coe]; exact ht) (Sampled E L T)
    obtain ⟨H,hH,s⟩ := liftSolution anc hl sol
    refine ⟨H,hH.trans (hK.trans ?_),s⟩
    apply Nat.le_floor
    apply (le_div_iff₀ hx').mpr
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg _))
    exact_mod_cast Nat.div_mul_le_self p k
  apply le_trans (Nat.cast_le.mpr (S_min W))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) (S n p)),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) L)]
end BH.Sample
#check BH.Sample.lemma13
#print BH.Sample.Worst
#print axioms BH.Sample.lemma13
