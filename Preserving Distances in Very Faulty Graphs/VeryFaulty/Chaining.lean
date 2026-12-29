import VeryFaulty.Core

namespace VeryFaulty.Unit
open Finset Sum
def pad (A : Block) (m : ℕ) : Block :=
  ⟨A.V ⊕ Fin m,join A.E ∅ ∅,inl A.s,inl A.t⟩

theorem hardPad {A : Block} {f a k : ℕ} (l : Hard A f a k) (m : ℕ) :
    Hard (pad A m) f a k := by
  refine ⟨clean_join l.clean (fun _ _ h => (notMem_empty _ h).elim),
    fun h => l.distinct (inl.inj h),?_⟩
  intro H sub hc
  change Edges (A.V ⊕ Fin m) at H
  obtain ⟨F,hf,nF,d,p,φ,hφ,hs,ht⟩ := l.gap (restrict (left (Fin m)) H A.E) (filter_subset _ _)
    ((restrict_card inl_injective).trans_lt hc)
  let D : Edges (Fin m) := ∅
  refine ⟨fail F D,fail_sub hf (empty_subset _),fail_card.trans (by simpa [D]),d,?_,
    Sum.elim φ (fun _ => 0),?_,hs,ht⟩
  · change Walk (join A.E ∅ ∅ \ fail F D) one (inl A.s) (inl A.t) d
    apply walk_map p inl
    intro x y he
    simpa only [mem_sdiff,jl,fl] using he
  · exact joined_potential sub hφ (fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩)
      (fun _ _ he => (notMem_empty _ he).elim)

theorem family (h q d : ℕ) (hq : 0 < q) (hd : 0 < d) :
    ∃ A : Block, Fintype.card A.V ≤ 6*q*(h+1)*(d+1)^(h+1) ∧
      Hard A (2*h*q) (2*q) (d^(2*h)) := by
  obtain ⟨T,B,g,_,hl,hc⟩ := selectors d hd h
  obtain ⟨A,ha,hh⟩ := repeatBlock (hardSingle g) q hq
  refine ⟨A,?_,?_⟩
  · rw [ha]
    change q*Fintype.card (T.V ⊕ T.V) ≤ _
    rw [Fintype.card_sum]
    exact (Nat.mul_le_mul_left q (Nat.add_le_add hc hc)).trans (by apply le_of_eq; ring)
  · rw [hl,← pow_mul,mul_comm h 2] at hh
    exact hh

theorem binomial_lower (d m : ℕ) (h : 2*m ≤ d) :
    (d+2)^m * (d-2*m) ≤ d^m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (d+2)*(d-2*(m+1)) ≤ (d-2*m)*d := by
      have he : d-2*m = d-2*(m+1)+2 := by omega
      rw [he,Nat.add_mul,Nat.add_mul]
      rw [Nat.mul_comm d]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _
    rw [pow_succ,pow_succ]
    calc
      _ = (d+2)^m*((d+2)*(d-2*(m+1))) := by ring
      _ ≤ (d+2)^m*((d-2*m)*d) := Nat.mul_le_mul_left _ hstep
      _ = ((d+2)^m*(d-2*m))*d := by ring
      _ ≤ (d^m*d)*d := Nat.mul_le_mul_right _ (ih (by omega))

theorem growth (d m : ℕ) (h : 4*m ≤ d) (hd : 0 < d) :
    (d+2)^m ≤ 2*d^m := by
  apply (Nat.mul_le_mul_right_iff hd).mp
  calc
    _ ≤ (d+2)^m * (2*(d-2*m)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((d+2)^m*(d-2*m)) := by ring
    _ ≤ 2*(d^m*d) := Nat.mul_le_mul_left _ (binomial_lower d m (by omega))
    _ = _ := by ring

theorem choose_d {n c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (hn : c*(4*m+1)^m ≤ n) :
    ∃ d, 0 < d ∧ c*(d+1)^m ≤ n ∧ n ≤ 2*c*d^m := by
  let P := fun d => c*(d+1)^m ≤ n
  have lower (a : ℕ) : a+1 ≤ c*(a+1)^m :=
    (Nat.le_pow hm).trans (Nat.le_mul_of_pos_left _ hc)
  have h0 : 4*m ≤ n := by have := lower (4*m); omega
  let d := Nat.findGreatest P n
  have hmin : 4*m ≤ d := Nat.le_findGreatest (P := P) h0 hn
  have hd : 0 < d := by omega
  have hcap : P d := Nat.findGreatest_spec (P := P) h0 hn
  have hd' : d+1 ≤ n := (lower d).trans hcap
  have hu : ¬P (d+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self d) hd'
  refine ⟨d,hd,hcap,?_⟩
  exact (Nat.le_of_not_ge hu).trans ((Nat.mul_le_mul_left c (growth d m hmin hd)).trans
    (by apply le_of_eq; ring))

/-- Theorem 3.1, integer powers, uniform constant and explicit threshold.
Every admissible H has E^(h+1) * (24 q h)^(2h) ≥ n^(2h). -/
theorem theorem31 (h q n : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hn : 6*q*(h+1)*(4*(h+1)+1)^(h+1) ≤ n) :
    ∃ A : Block, Fintype.card A.V = n ∧ Clean A.E ∧ A.s ≠ A.t ∧
      ∀ H, FT A.E H one {(A.s,A.t)} (2*h*q) (2*q-1) →
        n^(2*h) ≤ (24*q*h)^(2*h)*H.card^(h+1) := by
  obtain ⟨d,hd,hcap,hu⟩ := choose_d (by positivity) (by omega) hn
  obtain ⟨A,ha,hA⟩ := family h q d hq hd
  let m := n-Fintype.card A.V
  have he := hardPad hA m
  refine ⟨pad A m,?_,he.clean,he.distinct,?_⟩
  · change Fintype.card (A.V ⊕ Fin m) = n
    rw [Fintype.card_sum,Fintype.card_fin]; unfold m; omega
  intro H hft
  have hc : d^(2*h) ≤ H.card := by
    by_contra! bad
    exact (he.gap H hft.1 bad).blocks (mem_singleton_self _) (by omega) hft
  have hconst : 2*(6*q*(h+1)) ≤ 24*q*h := by
    calc
      _ ≤ 2*(6*q*(2*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  calc
    _ ≤ (24*q*h*d^(h+1))^(2*h) :=
      Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ hconst)) _
    _ = (24*q*h)^(2*h)*(d^(2*h))^(h+1) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm (h+1)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

end VeryFaulty.Unit
