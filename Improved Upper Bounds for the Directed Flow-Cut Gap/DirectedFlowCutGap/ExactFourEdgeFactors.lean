import DirectedFlowCutGap.ExactFourCycleEdgeFactor

/-! On four vertices every remaining demand path after deleting arcs of
weight at least one half is a three-edge path, with at most one per source.
Two such requirements at a time admit an integral cut at fractional cost. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped BigOperators NNReal ENNReal

private def hitsIfNonempty {E : Type*} (X R : Finset E) : Prop :=
  R.Nonempty → ∃ e ∈ R, e ∈ X

private theorem hit_two_sets {E : Type*} [DecidableEq E]
    (U A B : Finset E) (c w : E → ℝ≥0) (aU : A ⊆ U) (bU : B ⊆ U)
    (aWeight : A.Nonempty → 1 ≤ ∑ e ∈ A, w e)
    (bWeight : B.Nonempty → 1 ≤ ∑ e ∈ B, w e) :
    ∃ X ⊆ U, hitsIfNonempty X A ∧ hitsIfNonempty X B ∧
      (∑ e ∈ X, c e) ≤ ∑ e ∈ U, c e * w e := by
  classical
  let covers := U.powerset.filter (fun X => hitsIfNonempty X A ∧ hitsIfNonempty X B)
  have valid (X : Finset E) : X ∈ covers ↔ X ⊆ U ∧ hitsIfNonempty X A ∧ hitsIfNonempty X B := by
    simp only [covers, Finset.mem_filter, Finset.mem_powerset]
  have existsCover : covers.Nonempty := ⟨U, (valid U).mpr
    ⟨Finset.Subset.refl U, fun ⟨e, he⟩ => ⟨e, he, aU he⟩, fun ⟨e, he⟩ => ⟨e, he, bU he⟩⟩⟩
  obtain ⟨X, inCovers, cheapest⟩ := Finset.exists_min_image covers (fun Y => ∑ e ∈ Y, c e) existsCover
  obtain ⟨xU, xa, xb⟩ := (valid X).mp inCovers
  let price := ∑ e ∈ X, c e
  have one (e : E) (inU : e ∈ U) (ha : A.Nonempty → e ∈ A) (hb : B.Nonempty → e ∈ B) : price ≤ c e := by
    have allowed : ({e} : Finset E) ∈ covers := (valid _).mpr
      ⟨Finset.singleton_subset_iff.mpr inU, fun h => ⟨e, ha h, Finset.mem_singleton_self e⟩,
        fun h => ⟨e, hb h, Finset.mem_singleton_self e⟩⟩
    simpa only [price, Finset.sum_singleton] using cheapest _ allowed
  have two (x y : E) (hx : x ∈ A) (hy : y ∈ B) (different : x ≠ y) : price ≤ c x + c y := by
    have allowed : ({x, y} : Finset E) ∈ covers := (valid _).mpr
      ⟨by intro e he; rcases Finset.mem_insert.mp he with h | h
          · simpa only [h] using aU hx
          · simpa only [Finset.mem_singleton.mp h] using bU hy,
        fun _ => ⟨x, hx, Finset.mem_insert_self x _⟩,
        fun _ => ⟨y, hy, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩⟩
    have absent : x ∉ ({y} : Finset E) := by simpa using different
    simpa only [price, Finset.sum_insert absent, Finset.sum_singleton] using cheapest _ allowed
  let charge (a b : ℝ≥0) (e : E) := (if e ∈ A then a else 0) + (if e ∈ B then b else 0)
  have dual : ∃ a b : ℝ≥0, a+b = price ∧ (¬A.Nonempty → a=0) ∧ (¬B.Nonempty → b=0) ∧
      ∀ e, charge a b e ≤ c e := by
    by_cases ane : A.Nonempty
    · by_cases bne : B.Nonempty
      · obtain ⟨x, hx, least⟩ := Finset.exists_min_image A c ane
        let a := min price (c x)
        let b := price - a
        have amin : a ≤ price := min_le_left _ _
        have split : a+b = price := add_tsub_cancel_of_le amin
        refine ⟨a,b,split,fun h => (h ane).elim,fun h => (h bne).elim,?_⟩
        intro e
        by_cases ea : e ∈ A
        · by_cases eb : e ∈ B
          · simpa only [charge, ite_eq_left ea, ite_eq_left eb, split] using one e (aU ea) (fun _ => ea) (fun _ => eb)
          · simpa only [charge, ite_eq_left ea, ite_eq_right eb, add_zero] using
              (min_le_right price (c x)).trans (least e ea)
        · by_cases eb : e ∈ B
          · have different : x ≠ e := fun h => ea (h ▸ hx)
            have separate : price ≤ c x + c e := two x e hx eb different
            have upper : b ≤ c e := by
              by_cases h : price ≤ c x
              · simp [b, a, min_eq_left h]
              · dsimp only [b, a]
                rw [min_eq_right (le_of_not_ge h), tsub_le_iff_right]
                simpa only [add_comm] using separate
            simpa only [charge, ite_eq_right ea, ite_eq_left eb, zero_add] using upper
          · simp [charge, ea, eb]
      · refine ⟨price,0,add_zero _,fun h => (h ane).elim,fun _ => rfl,?_⟩
        intro e
        by_cases ea : e ∈ A
        · simpa [charge, ea] using one e (aU ea) (fun _ => ea) (fun h => (bne h).elim)
        · simp [charge, ea]
    · by_cases bne : B.Nonempty
      · refine ⟨0,price,zero_add _,fun _ => rfl,fun h => (h bne).elim,?_⟩
        intro e
        by_cases eb : e ∈ B
        · simpa [charge, eb] using one e (bU eb) (fun h => (ane h).elim) (fun _ => eb)
        · simp [charge, eb]
      · have allowed : (∅ : Finset E) ∈ covers := (valid _).mpr
          ⟨Finset.empty_subset _, fun h => (ane h).elim, fun h => (bne h).elim⟩
        have zero : price = 0 := le_antisymm (by simpa [price] using cheapest _ allowed) bot_le
        exact ⟨0,0,by simp [zero],fun _ => rfl,fun _ => rfl,fun e => by simp [charge]⟩
  obtain ⟨a,b,split,az,bz,dualBound⟩ := dual
  have mass (R : Finset E) (m : ℝ≥0) (weight : R.Nonempty → 1 ≤ ∑ e ∈ R, w e)
      (vacant : ¬R.Nonempty → m=0) : m ≤ m * (∑ e ∈ R, w e) := by
    by_cases h : R.Nonempty
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight h) (show 0 ≤ m from bot_le)
    · simp [vacant h]
  have cost (R : Finset E) (m : ℝ≥0) (sub : R ⊆ U) :
      (∑ e ∈ U, (if e ∈ R then m else 0) * w e) = m * (∑ e ∈ R, w e) := by
    rw [Finset.mul_sum, ← Finset.sum_subset sub (fun e _ absent => by simp [absent])]
    exact Finset.sum_congr rfl (fun e he => by simp [he])
  refine ⟨X,xU,xa,xb,?_⟩
  calc
    price = a+b := split.symm
    _ ≤ a*(∑ e ∈ A, w e) + b*(∑ e ∈ B, w e) := add_le_add (mass A a aWeight az) (mass B b bWeight bz)
    _ = ∑ e ∈ U, charge a b e * w e := by
      simp only [charge, add_mul, Finset.sum_add_distrib, cost A a aU, cost B b bU]
    _ ≤ ∑ e ∈ U, c e * w e := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (dualBound e) (by positivity))

private abbrev Arc := Fin 4 × Fin 4

private def lightPath {G : Digraph (Fin 4)} {s t : Fin 4} (w : Arc → ℝ≥0) (p : SimplePath G s t) : Prop :=
  ∀ e ∈ p.edges, w e < 1/2

private theorem demand_path_weight {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {s t : Fin 4}
    (demand : (s,t) ∈ edgeThresholdDemands G w) (p : SimplePath G s t) : 1 ≤ p.edgeWeight w :=
  (isFractionalEdgeCut_iff G w _).mp (isFractionalEdgeCut_thresholdDemands G w) s t demand p

private theorem demand_walk_weight {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {s t : Fin 4}
    (demand : (s,t) ∈ edgeThresholdDemands G w) (p : DirectedWalk G s t) : 1 ≤ p.edgeWeight w :=
  (isFractionalEdgeCut_iff_all_walks G w _).mp (isFractionalEdgeCut_thresholdDemands G w) s t demand p

private theorem light_path_length {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {s t : Fin 4}
    (p : SimplePath G s t) (demand : (s,t) ∈ edgeThresholdDemands G w) (light : lightPath w p) :
    p.edgeLength = 3 := by
  have long := demand_path_weight demand p
  have bound : p.edgeLength < 4 := by simpa only [Fintype.card_fin] using p.edgeLength_lt_card
  by_contra different
  have present : p.edges.Nonempty := by
    by_contra absent
    rw [Finset.not_nonempty_iff_eq_empty] at absent
    simp [SimplePath.edgeWeight, absent] at long
  obtain ⟨e, member⟩ := present
  have strict : p.edgeWeight w < ∑ _e ∈ p.edges, (1/2 : ℝ≥0) :=
    Finset.sum_lt_sum (fun x hx => (light x hx).le) ⟨e, member, light e member⟩
  have count : (p.edges.card : ℝ≥0) ≤ 2 := by
    rw [p.card_edges]
    exact_mod_cast (show p.edgeLength ≤ 2 by omega)
  have small : (∑ _e ∈ p.edges, (1/2 : ℝ≥0)) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (2 : ℝ≥0) * (1/2) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = 1 := by norm_num
  exact (not_lt_of_ge long) (strict.trans_le small)

private theorem no_light_arc {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {a b : Fin 4}
    (demand : (a,b) ∈ edgeThresholdDemands G w) (adj : G.Adj a b) (light : w (a,b) < 1/2) : False := by
  have long : 1 ≤ w (a,b) := by
    simpa only [DirectedWalk.edgeWeight, add_zero] using demand_walk_weight demand
      (DirectedWalk.cons adj (DirectedWalk.refl b))
  exact (not_lt_of_ge long) (light.trans (by norm_num))

private theorem no_two_light_arcs {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {a b d : Fin 4}
    (demand : (a,d) ∈ edgeThresholdDemands G w) (ab : G.Adj a b) (bd : G.Adj b d)
    (lightAB : w (a,b) < 1/2) (lightBD : w (b,d) < 1/2) : False := by
  have long : 1 ≤ w (a,b) + w (b,d) := by
    simpa only [DirectedWalk.edgeWeight, add_zero] using demand_walk_weight demand
      (DirectedWalk.cons ab (DirectedWalk.cons bd (DirectedWalk.refl d)))
  have short := add_lt_add lightAB lightBD
  exact (not_lt_of_ge long) (short.trans_eq (by norm_num))

/-- Any two light threshold-one paths with the same start have the same
edge set. The earlier path forbids each possible shortcut. -/
private theorem light_paths_same_edges {G : Digraph (Fin 4)} {w : Arc → ℝ≥0} {s t u : Fin 4}
    (p : SimplePath G s t) (q : SimplePath G s u) (pt : (s,t) ∈ edgeThresholdDemands G w)
    (qt : (s,u) ∈ edgeThresholdDemands G w) (pl : lightPath w p) (ql : lightPath w q) :
    p.edges = q.edges := by
  have hp := light_path_length p pt pl
  have hq := light_path_length q qt ql
  obtain ⟨d,v,v0,v3,injV,adjV⟩ := p
  obtain ⟨e,z,z0,z3,injZ,adjZ⟩ := q
  change d = 3 at hp
  change e = 3 at hq
  subst d
  subst e
  let pp : SimplePath G s t := ⟨3,v,v0,v3,injV,adjV⟩
  let qq : SimplePath G s u := ⟨3,z,z0,z3,injZ,adjZ⟩
  have pLight (i : Fin 3) : w (v i.castSucc,v i.succ) < 1/2 := pl _ (pp.edgeAt_mem_edges i)
  have qLight (i : Fin 3) : w (z i.castSucc,z i.succ) < 1/2 := ql _ (qq.edgeAt_mem_edges i)
  have cover : Function.Surjective v := Finite.injective_iff_surjective.mp injV
  have demanded : (v 0,v 3) ∈ edgeThresholdDemands G w := by
    change v 0 = s at v0
    change v 3 = t at v3
    rw [v0, v3]
    exact pt
  have first : z 0 = v 0 := z0.trans v0.symm
  have second : z 1 = v 1 := by
    obtain ⟨j,hj⟩ := cover (z 1)
    have adj : G.Adj (z 0) (z 1) := adjZ (0 : Fin 3)
    have light : w (z 0,z 1) < 1/2 := qLight (0 : Fin 3)
    fin_cases j
    · change v 0 = z 1 at hj
      exact ((by decide : (1 : Fin 4) ≠ 0) (injZ (hj.symm.trans first.symm))).elim
    · exact hj.symm
    · change v 2 = z 1 at hj
      rw [first, ← hj] at adj light
      exact (no_two_light_arcs demanded adj (adjV (2 : Fin 3)) light (pLight (2 : Fin 3))).elim
    · change v 3 = z 1 at hj
      rw [first, ← hj] at adj light
      exact (no_light_arc demanded adj light).elim
  have third : z 2 = v 2 := by
    obtain ⟨j,hj⟩ := cover (z 2)
    have adj : G.Adj (z 1) (z 2) := adjZ (1 : Fin 3)
    have light : w (z 1,z 2) < 1/2 := qLight (1 : Fin 3)
    fin_cases j
    · change v 0 = z 2 at hj
      exact ((by decide : (2 : Fin 4) ≠ 0) (injZ (hj.symm.trans first.symm))).elim
    · change v 1 = z 2 at hj
      exact ((by decide : (2 : Fin 4) ≠ 1) (injZ (hj.symm.trans second.symm))).elim
    · exact hj.symm
    · change v 3 = z 2 at hj
      rw [second, ← hj] at adj light
      exact (no_two_light_arcs demanded (adjV (0 : Fin 3)) adj (pLight (0 : Fin 3)) light).elim
  have fourth : z 3 = v 3 := by
    obtain ⟨j,hj⟩ := cover (z 3)
    fin_cases j
    · change v 0 = z 3 at hj
      exact ((by decide : (3 : Fin 4) ≠ 0) (injZ (hj.symm.trans first.symm))).elim
    · change v 1 = z 3 at hj
      exact ((by decide : (3 : Fin 4) ≠ 1) (injZ (hj.symm.trans second.symm))).elim
    · change v 2 = z 3 at hj
      exact ((by decide : (3 : Fin 4) ≠ 2) (injZ (hj.symm.trans third.symm))).elim
    · exact hj.symm
  have sequence : z = v := by
    funext i
    fin_cases i
    · exact first
    · exact second
    · exact third
    · exact fourth
  change Finset.univ.image (fun i : Fin 3 => (v i.castSucc,v i.succ)) =
    Finset.univ.image (fun i : Fin 3 => (z i.castSucc,z i.succ))
  rw [sequence]

theorem efg_four_le_two (W : ℝ≥0) : efg 4 W ≤ 2 := by
  apply efg_le
  intro G w _
  classical
  let heavy := (graphEdges G).filter (fun e => (1/2 : ℝ≥0) ≤ w e)
  let light := graphEdges G \ heavy
  let has (s : Fin 4) := ∃ t, ∃ p : SimplePath G s t, (s,t) ∈ edgeThresholdDemands G w ∧ lightPath w p
  let chosen (s : Fin 4) (h : has s) : SimplePath G s (Classical.choose h) :=
    Classical.choose (Classical.choose_spec h)
  have chosenDemand (s : Fin 4) (h : has s) : (s,Classical.choose h) ∈ edgeThresholdDemands G w :=
    (Classical.choose_spec (Classical.choose_spec h)).1
  have chosenLight (s : Fin 4) (h : has s) : lightPath w (chosen s h) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  let required (s : Fin 4) : Finset Arc := if h : has s then (chosen s h).edges else ∅
  have lightSubset : light ⊆ graphEdges G := Finset.sdiff_subset
  have heavySubset : heavy ⊆ graphEdges G := Finset.filter_subset _ _
  have requiredSubset (s : Fin 4) : required s ⊆ light := by
    intro e member
    by_cases h : has s
    · simp only [required, dite_eq_left h] at member
      refine Finset.mem_sdiff.mpr ⟨(chosen s h).edges_subset_graphEdges member, ?_⟩
      intro inHeavy
      exact (not_le_of_gt (chosenLight s h e member)) (Finset.mem_filter.mp inHeavy).2
    · simp only [required, dite_eq_right h, Finset.notMem_empty] at member
  have requiredWeight (s : Fin 4) (hne : (required s).Nonempty) : 1 ≤ ∑ e ∈ required s, w e := by
    by_cases h : has s
    · simpa only [required, dite_eq_left h, SimplePath.edgeWeight] using
        demand_path_weight (chosenDemand s h) (chosen s h)
    · simp only [required, dite_eq_right h, Finset.not_nonempty_empty] at hne
  have requiredEdges {s t : Fin 4} (p : SimplePath G s t) (hp : (s,t) ∈ edgeThresholdDemands G w)
      (hl : lightPath w p) : required s = p.edges := by
    have h : has s := ⟨t,p,hp,hl⟩
    simpa only [required, dite_eq_left h] using
      light_paths_same_edges (chosen s h) p (chosenDemand s h) hp (chosenLight s h) hl
  refine ⟨by positivity, fun c => ?_⟩
  obtain ⟨X, xLight, hit0, hit1, paidX⟩ := hit_two_sets light (required 0) (required 1) c w
    (requiredSubset 0) (requiredSubset 1) (requiredWeight 0) (requiredWeight 1)
  obtain ⟨Y, yLight, hit2, hit3, paidY⟩ := hit_two_sets light (required 2) (required 3) c w
    (requiredSubset 2) (requiredSubset 3) (requiredWeight 2) (requiredWeight 3)
  let cut := heavy ∪ (X ∪ Y)
  have actual : cut ⊆ graphEdges G := Finset.union_subset heavySubset
    (Finset.union_subset (xLight.trans lightSubset) (yLight.trans lightSubset))
  refine ⟨cut, actual, ?_, ?_⟩
  · intro s t demand p
    by_cases early : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e, hp, hh⟩ := early
      exact ⟨e, hp, Finset.mem_union_left _ hh⟩
    · have hl : lightPath w p := by
        intro e hp
        apply lt_of_not_ge
        intro weight
        exact early ⟨e, hp, Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges hp, weight⟩⟩
      have same := requiredEdges p demand hl
      have hne : (required s).Nonempty := by
        rw [same]
        apply Finset.card_pos.mp
        rw [p.card_edges, light_path_length p demand hl]
        decide
      have hit : ∃ e ∈ required s, e ∈ X ∪ Y := by
        fin_cases s
        · obtain ⟨e, req, hx⟩ := hit0 hne
          exact ⟨e, req, Finset.mem_union_left _ hx⟩
        · obtain ⟨e, req, hx⟩ := hit1 hne
          exact ⟨e, req, Finset.mem_union_left _ hx⟩
        · obtain ⟨e, req, hy⟩ := hit2 hne
          exact ⟨e, req, Finset.mem_union_right _ hy⟩
        · obtain ⟨e, req, hy⟩ := hit3 hne
          exact ⟨e, req, Finset.mem_union_right _ hy⟩
      obtain ⟨e, req, selected⟩ := hit
      exact ⟨e, same ▸ req, Finset.mem_union_right _ selected⟩
  · have partition : (∑ e ∈ light, c e * w e) + (∑ e ∈ heavy, c e * w e) = weightedEdgeCost G c w :=
      Finset.sum_sdiff heavySubset
    have unionPaid (A B : Finset Arc) : (∑ e ∈ A ∪ B, c e) ≤ (∑ e ∈ A, c e) + (∑ e ∈ B, c e) := by
      calc
        _ ≤ (∑ e ∈ A ∪ B, c e) + (∑ e ∈ A ∩ B, c e) := le_add_of_nonneg_right bot_le
        _ = _ := Finset.sum_union_inter
    have heavyPaid : (∑ e ∈ heavy, c e) ≤ 2 * (∑ e ∈ heavy, c e * w e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have enough : (1 : ℝ≥0) ≤ 2 * w e := by
        calc
          _ = (2 : ℝ≥0) * (1/2) := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp he).2 (by norm_num)
      calc
        c e = 1 * c e := (one_mul _).symm
        _ ≤ (2*w e) * c e := mul_le_mul_of_nonneg_right enough (by positivity)
        _ = _ := by ring
    have lightPaid : (∑ e ∈ X ∪ Y, c e) ≤ 2 * (∑ e ∈ light, c e*w e) := by
      rw [two_mul]
      exact (unionPaid X Y).trans (add_le_add paidX paidY)
    have total : edgeCutCost G c cut ≤ 2 * weightedEdgeCost G c w := by
      rw [edgeCutCost_eq_sum_of_subset G c actual, ← partition, mul_add, add_comm (2 * (∑ e ∈ light, c e*w e))]
      exact (unionPaid heavy (X ∪ Y)).trans (add_le_add heavyPaid lightPaid)
    exact_mod_cast total

theorem efg_four_eq_two {W : ℝ≥0} (large : 1 < W) : efg 4 W = 2 :=
  le_antisymm (efg_four_le_two W) (two_le_efg_four_of_one_lt large)

end

end DirectedFlowCutGap.ExactFlowCutGap
