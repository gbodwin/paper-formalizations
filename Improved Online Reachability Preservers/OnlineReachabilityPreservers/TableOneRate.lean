import OnlineReachabilityPreservers.TableOneGap

/-! Graph estimates at fixed interior exponents of the online iteration. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.TableOne

open Filter Set Finset

universe u

/-- The exact linear crossover of the first term. -/
theorem first_normalized {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (a : ℝ) :
    n^a*p^(2-2*a) = n*(p^2/n)^(1-a) := by
  rw [Real.div_rpow (sq_nonneg _) hn.le, ← Real.rpow_natCast_mul hp.le 2,
    ← mul_div_assoc, eq_div_iff (by positivity)]
  push_cast
  rw [show (2:ℝ)*(1-a) = 2-2*a by ring, mul_right_comm,
    ← Real.rpow_add hn, show a+(1-a)=1 by ring, Real.rpow_one]

/-- Moving to a smaller first exponent is safe with the linear term. -/
theorem first_le {A a n p : ℝ} (ha : A ≤ a) (hu : a ≤ 1)
    (hn : 0 < n) (hp : 0 < p) : n^a*p^(2-2*a) ≤ max n (n^A*p^(2-2*A)) := by
  rw [first_normalized hn hp, first_normalized hn hp]
  rcases le_total (p^2/n) 1 with h|h
  · exact le_max_of_le_left (mul_le_of_le_one_right hn.le
      (Real.rpow_le_one (by positivity) h (sub_nonneg.mpr hu)))
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_left ha 1)) hn.le)

/-- Keep the additive request count from path compression through the SCC lift. -/
theorem lift_with_pairs {a b C : ℝ} (prior : OnlineIncidenceBound.{u,0} a b C)
    {V : Type u} [LinearOrder V] [Fintype V] (G : Arcs V) (D : List (V × V)) :
    let n : ℝ := Fintype.card V
    let p : ℝ := D.length
    ((sinkPreserver G D).card:ℝ)+p ≤ C*onlineRate a b n p + 2*n := by
  let Q := condensation G
  let E := D.map (projectDemand G)
  let paths := topologicalPaths Q (compressed Q E)
  let W := Set.range (reverseTopologicalKey Q)
  let : Fintype (Set.range (reverseTopologicalKey Q)) := Fintype.ofEquiv V (topologicalEquiv Q)
  have dag : IsDAG Q := condensation_dag G
  have bound := prior W (Fin E.length) paths (orderedCompression_free dag E)
  have count : (∑ i : Fin E.length, (paths i).card) = (forwardRun Q E).card+E.length := by
    simpa only [paths, topologicalPaths, card_map] using compressed_total dag E
  rw [← Nat.cast_sum, count, ← Fintype.card_congr (topologicalEquiv Q), Fintype.card_fin,
    show E.length = D.length by simp [E], Nat.cast_add] at bound
  have overhead : ((sinkPreserver G D).card:ℝ) ≤
      ((forwardRun Q E).card:ℝ)+2*(Fintype.card V:ℝ) := by
    exact_mod_cast (sinkPreserver_spec G D).2.2
  dsimp only
  linarith only [bound,overhead]

/-- A uniform online bound for every prefix of every request sequence. -/
def Guarantee (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∀ (V : Type u) [LinearOrder V] [Fintype V] (G : Arcs V),
    (∀ D E : List (V × V), D <+: E → sinkPreserver G D ⊆ sinkPreserver G E) ∧
    ∀ D : List (V × V),
      let H := sinkPreserver G D
      H ⊆ G ∧ Preserves G H D ∧ (H.card:ℝ) ≤ K*F (Fintype.card V) D.length

/-- Any two fixed exponents strictly inside the limiting pair work together
without vertex slack, including on repeated requests and at zero budgets. -/
theorem interior {α A B : ℝ} (ha : α ∈ Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) (hA : A < (2+α)/(3+α)) (hB : B < α) (h0 : 0 ≤ B) :
    Guarantee.{u} (fun n p => n + n^A*p^(2-2*A) + n^(2-2*B)*p^B) := by
  obtain ⟨_, sec, fst, clim, alim⟩ := theorem38_exponent_limits ha hz
  obtain ⟨k,ak,bk⟩ := ((alim.eventually (Ioi_mem_nhds hA)).and
    (clim.eventually (Ioi_mem_nhds hB))).exists
  obtain ⟨C,hC,prior⟩ := theorem38_acyclic_iteration.{u,0} k
  have a1 : onlineFirstExponent k ≤ 1 := by linarith [(fst k).2]
  have b1 : onlineSecondExponent k ≤ 1 := by linarith [(sec k).2,ha.2]
  have B1 : B ≤ 1 := by linarith [ha.2]
  refine ⟨C+2, by linarith, ?_⟩
  intro V _ _ G
  refine ⟨fun _ _ h => sinkPreserver_prefix G h, ?_⟩
  intro D
  obtain ⟨sub, correct, _⟩ := sinkPreserver_spec G D
  refine ⟨sub, correct, ?_⟩
  let H := sinkPreserver G D
  let n : ℝ := Fintype.card V
  let p : ℝ := D.length
  let F := n + n^A*p^(2-2*A) + n^(2-2*B)*p^B
  change (H.card:ℝ) ≤ (C+2)*F
  have cp : 0 ≤ C := by linarith
  have F0 : 0 ≤ F := by dsimp only [F]; positivity
  have gF : n^(2-2*B)*p^B ≤ F := le_add_of_nonneg_left (by positivity)
  have cap : (H.card:ℝ) ≤ n^2 := by
    have h := card_le_univ H
    rw [Fintype.card_prod, ← pow_two] at h
    change (H.card:ℝ) ≤ (Fintype.card V:ℝ)^2
    exact_mod_cast h
  by_cases n0 : Fintype.card V = 0
  · have z : n = 0 := by change (Fintype.card V:ℝ)=0; exact_mod_cast n0
    rw [z, zero_pow (by decide : 2 ≠ 0)] at cap
    exact cap.trans (by positivity)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n0)
  by_cases p0 : D = []
  · have z : H = ∅ := by simp [H, sinkPreserver, liftedRun, p0]
    rw [z, Finset.card_empty, Nat.cast_zero]
    positivity
  have hp : 0 < p := Nat.cast_pos.mpr (List.length_pos_iff.mpr p0)
  rcases le_total p (n^2) with small|large
  · have nF : n ≤ F := (le_add_of_nonneg_right (by positivity :
        0 ≤ n^A*p^(2-2*A))).trans (le_add_of_nonneg_right (by positivity))
    have fF : n^A*p^(2-2*A) ≤ F :=
      (le_add_of_nonneg_left hn.le).trans (le_add_of_nonneg_right (by positivity))
    have pF := (pairs_le_mixed B1 hn.le hp small).trans gF
    have rate : onlineRate (onlineFirstExponent k) (onlineSecondExponent k) n p ≤ F :=
      max_le nF (max_le ((first_le (le_of_lt ak) a1 hn hp).trans (max_le nF fF))
        (max_le ((mixed_term_le (le_of_lt bk) b1 hn hp).trans (max_le gF pF)) pF))
    have bound : (H.card:ℝ)+p ≤
        C*onlineRate (onlineFirstExponent k) (onlineSecondExponent k) n p + 2*n :=
      lift_with_pairs prior G D
    linarith only [bound,hp,nF,mul_le_mul_of_nonneg_left rate cp]
  · have atCap := pairs_le_mixed B1 hn.le (sq_pos_of_pos hn) le_rfl
    have cF := atCap.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg n) large h0) (by positivity)).trans gF)
    exact cap.trans (cF.trans (le_mul_of_one_le_left F0 (by linarith)))

/-- The exact exponents from substituting 0.7 as in the footnote to Theorem 1. -/
theorem footnote :
    Guarantee.{u} (fun n p => n + n^(27/37:ℝ)*p^(20/37:ℝ) + n^(3/5:ℝ)*p^(7/10:ℝ)) := by
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  have ha' : 27/37 < (2+α)/(3+α) := by
    rw [lt_div_iff₀ (by linarith [ha.1] : 0 < 3+α)]
    linarith [ha.1]
  simpa only [show (2:ℝ)-2*(27/37)=20/37 by norm_num,
    show (2:ℝ)-2*(7/10)=3/5 by norm_num] using interior.{u} ha hz ha' ha.1 (by norm_num)

end OnlineReachabilityPreservers.TableOne
