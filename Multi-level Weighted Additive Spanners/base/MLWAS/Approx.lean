import MLWAS.Decay
namespace MLWAS
open Finset
noncomputable section
open scoped Classical

variable {V E : Type} {G : Graph V} {H : Edges V} {S : ℕ → Finset V}
  {T : Finset V} {B L : ℕ} {P : Problem E} {f R : ℕ → Finset E}

theorem rates_le (ex : Exact P f) (feas : Feasible P L R) :
    ∑ k ∈ range (depth L), 2^k * (f (first k)).card ≤ 4 * cost L R := by
  unfold depth
  split
  next h =>
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl
    · simp [cost]
    · simpa [cost,first] using ((ex 0).2 _ (feas.1 0 (by decide))).trans
        (show (R 0).card ≤ 4*(R 0).card by omega)
  next h =>
    have lt : 2^Nat.log 2 (L-1) < L := by
      have := Nat.pow_log_le_self 2 (show L-1 ≠ 0 by omega)
      omega
    exact (dyadic ex feas _ lt).trans (Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg (range_mono lt.le) (fun _ _ _ => Nat.zero_le _)))

theorem approx_round {q : ℝ} (hq : 0 ≤ q) (ok : ∀ i < L, Valid P i (f i))
    (ap : ∀ i < L, ∀ H, Valid P i H → ((f i).card : ℝ) ≤ q * H.card)
    (feas : Feasible P L R) :
    Feasible P L (rounding L f) ∧ (cost L (rounding L f):ℝ) ≤ 4*q*cost L R := by
  obtain ⟨e,he⟩ := exact_exists P
  refine ⟨round_valid ok,(Nat.cast_le.mpr (propagate_cost ..)).trans ?_⟩
  calc
    _ ≤ q * (↑(∑ k ∈ range (depth L), 2^k * (e (first k)).card) : ℝ) := by
      rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro k hk
      rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ap _ (inside_round (mem_range.mp hk)) _ (he _).1)
        (Nat.cast_nonneg _)
    _ ≤ q * (↑(4*cost L R) : ℝ) := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (rates_le he feas)) hq
    _ = _ := by push_cast; ring

def ConnectedOn (G : Graph V) (T : Finset V) :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ d, Walk G G.E x y d

theorem incident (h : ∀ x ∈ T, ∃ y, s(x,y) ∈ H) : T.card ≤ 2*H.card := by
  have sub : T ⊆ H.biUnion Sym2.toFinset := by
    intro x hx
    obtain ⟨y,he⟩ := h x hx
    exact mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [Nat.mul_comm]
  simpa using sum_le_sum (s := H) (f := fun e => e.toFinset.card) (g := fun _ => 2)
    fun e _ => by rw [Sym2.card_toFinset]; split <;> decide

theorem lower (conn : ConnectedOn G T) (size : 1 < T.card) (ok : Spans G H B T) :
    T.card ≤ 2*H.card := by
  apply incident
  intro x hx
  obtain ⟨y,hy,n⟩ := exists_mem_ne size x
  obtain ⟨d,r⟩ := conn x hx y hy
  obtain ⟨k,p,_⟩ := ok.2 x hx y hy d r
  cases p with
  | nil => contradiction
  | cons e _ => exact ⟨_,e⟩

variable [Fintype V]

/-- The printed construction pays at most a linear level factor without decay. -/
theorem rate_sum (L : ℕ) : ∑ k ∈ range (depth L), 2^k ≤ 4*L := by
  have id : ∀ j, (∑ k ∈ range j, 2^k) + 1 = 2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ]; omega
  have e := id (depth L)
  unfold depth at *
  split at e
  next h =>
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl <;> simp
  next h =>
    rw [ite_eq_right h]
    rw [pow_add] at e
    have := Nat.pow_log_le_self 2 (show L-1 ≠ 0 by omega)
    norm_num at e
    omega

theorem all_levels (G : Graph V) (nested : Antitone S) (L : ℕ) :
    Feasible (network G (2*G.W) S nested) L (rounding L (solve G ∘ S)) ∧
    (cost L (rounding L (solve G ∘ S)):ℝ) ≤
      4 * L * (24 * Fintype.card V * G.W * Real.sqrt (S 0).card) := by
  refine ⟨round_valid fun i _ => (subsetwise G (S i)).1,
    (Nat.cast_le.mpr (propagate_cost ..)).trans ?_⟩
  calc
    _ ≤ (↑(∑ k ∈ range (depth L), 2^k : ℕ) : ℝ) *
        (24 * Fintype.card V * G.W * Real.sqrt (S 0).card) := by
      rw [Nat.cast_sum,Nat.cast_sum,sum_mul]
      apply sum_le_sum
      intro i _
      rw [Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (subsetwise G (S (first i))).2.trans
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (Nat.cast_le.mpr (card_le_card (nested (Nat.zero_le _))))) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast rate_sum L

theorem level_factor (nested : Antitone S) (pos : 0 < L)
    (conn : ConnectedOn G (S 0)) (size : 1 < (S 0).card)
    {R : ℕ → Edges V} (feas : Feasible (network G (2*G.W) S nested) L R) :
    (cost L (rounding L (solve G ∘ S)):ℝ) * Real.sqrt (S 0).card ≤
      192 * L * Fintype.card V * G.W * cost L R := by
  have h := lower conn size (B := 2*G.W) (H := R 0) (feas.1 0 pos)
  have z : (R 0).card ≤ cost L R :=
    single_le_sum (f := fun i => (R i).card) (fun _ _ => Nat.zero_le _) (mem_range.mpr pos)
  have w : ((S 0).card : ℝ) ≤ 2*cost L R := by exact_mod_cast h.trans (Nat.mul_le_mul_left 2 z)
  apply (mul_le_mul_of_nonneg_right (all_levels G nested L).2 (Real.sqrt_nonneg _)).trans
  calc
    _ = 96 * (L:ℝ) * Fintype.card V * G.W * (S 0).card := by
      have e := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (S 0).card)
      linear_combination 96 * (L:ℝ) * Fintype.card V * G.W * e
    _ ≤ 96 * (L:ℝ) * Fintype.card V * G.W * (2*cost L R) :=
      mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by ring


/-- Keep the Section 2 solver on large connected demands. Use the exact
    Section 4 routine on the rest. This fallback can be exponential. -/
def large (G : Graph V) (S : ℕ → Finset V) (i : ℕ) :=
  ConnectedOn G (S i) ∧ 1 < (S i).card ∧ (S 0).card ≤ 2*(S i).card

def hybrid (G : Graph V) (S : ℕ → Finset V) (e : ℕ → Edges V) (i : ℕ) :=
  if large G S i then solve G (S i) else e i

theorem theorem_five_fallback (nested : Antitone S)
    (hw : 1 ≤ G.W) (hs : 0 < (S 0).card)
    {e R : ℕ → Edges V} (ex : Exact (network G (2*G.W) S nested) e)
    (feas : Feasible (network G (2*G.W) S nested) L R) :
    Feasible (network G (2*G.W) S nested) L (rounding L (hybrid G S e)) ∧
    (cost L (rounding L (hybrid G S e)):ℝ) ≤
      4*(96*Fintype.card V*G.W / Real.sqrt (S 0).card)*cost L R := by
  have r := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hs)
  have rr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (S 0).card)
  have big : 1 ≤ (96:ℝ)*Fintype.card V*G.W / Real.sqrt (S 0).card := by
    apply (le_div_iff₀ r).mpr
    have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
    have n : ((S 0).card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ (S 0)
    have s : (1:ℝ) ≤ Real.sqrt (S 0).card :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ (S 0).card from hs))
    nlinarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  apply approx_round (zero_le_one.trans big) _ _ feas
  · intro i _
    unfold hybrid
    split
    · exact (subsetwise G (S i)).1
    · exact (ex _).1
  · intro i _ H ok
    unfold hybrid
    split
    next h =>
      obtain ⟨conn,size,ratio⟩ := h
      have bound := lower conn size (B := 2*G.W) (H := H) ok
      have hs0 : ((S 0).card:ℝ) ≤ 4 * H.card := by
        exact_mod_cast (show (S 0).card ≤ 4*H.card by omega)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ r).mpr
      calc
        _ ≤ (24 * Fintype.card V * G.W * Real.sqrt (S 0).card)*Real.sqrt (S 0).card := by
          apply mul_le_mul_of_nonneg_right _ r.le
          apply (subsetwise G (S i)).2.trans
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (Nat.cast_le.mpr (card_le_card (nested (Nat.zero_le _))))) (by positivity)
        _ = 24 * (Fintype.card V:ℝ) * G.W * (S 0).card := by rw [mul_assoc,← sq,rr]
        _ ≤ 24 * (Fintype.card V:ℝ) * G.W * (4*H.card) :=
          mul_le_mul_of_nonneg_left hs0 (by positivity)
        _ = _ := by ring
    next _ =>
      exact (Nat.cast_le.mpr ((ex i).2 H ok)).trans (le_mul_of_one_le_left (by positivity) big)

end
end MLWAS
