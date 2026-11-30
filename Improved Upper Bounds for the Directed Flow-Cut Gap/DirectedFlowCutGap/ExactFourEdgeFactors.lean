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

private theorem shortcut_light {V : Type*} [DecidableEq V] {G : Digraph V} {s t : V}
    (p : SimplePath G s t) (i j : Fin (p.edgeLength+1)) (skip : i.val+1 < j.val)
    (adj : G.Adj (p.vertex i) (p.vertex j)) (w : V × V → ℝ≥0) (c : ℝ≥0)
    (thin : ∀ e ∈ p.edges, w e < c) (shortcut : w (p.vertex i,p.vertex j) < c) :
    ∃ q : SimplePath G s t, q.edgeLength < p.edgeLength ∧ ∀ e ∈ q.edges, w e < c := by
  let remove := j.val-i.val-1
  let size := p.edgeLength-remove
  have hu : i.val+1 ≤ size := by
    have hj := j.isLt
    dsimp [size, remove]
    omega
  let ix (k : Fin (size+1)) : Fin (p.edgeLength+1) :=
    ⟨if k.val ≤ i.val then k.val else k.val+remove,by
      have hk := k.isLt
      dsimp [size] at hk
      split <;> omega⟩
  have before (k : Fin (size+1)) (h : k.val ≤ i.val) : (ix k).val = k.val := by simp [ix,h]
  have after (k : Fin (size+1)) (h : i.val < k.val) : (ix k).val = k.val+remove := by
    simp [ix,not_le.mpr h]
  have actual (k : Fin size) :
      (∃ l : Fin p.edgeLength, ix k.castSucc = l.castSucc ∧ ix k.succ = l.succ) ∨
      (ix k.castSucc = i ∧ ix k.succ = j) := by
    by_cases h : k.val < i.val
    · refine Or.inl ⟨⟨k.val,by dsimp [size] at k; omega⟩,Fin.ext ?_,Fin.ext ?_⟩
      · exact before k.castSucc (by simpa using h.le)
      · exact before k.succ (by change k.val+1 ≤ i.val; omega)
    · by_cases same : k.val = i.val
      · refine Or.inr ⟨Fin.ext ?_,Fin.ext ?_⟩
        · exact (before k.castSucc (by simpa using same.le)).trans same
        · rw [after k.succ (by change i.val < k.val+1; omega)]
          change k.val+1+remove = j.val
          dsimp [remove]
          omega
      · have later : i.val < k.val := by omega
        have kfit := k.isLt
        dsimp only [size] at kfit
        refine Or.inl ⟨⟨k.val+remove,by omega⟩,Fin.ext ?_,Fin.ext ?_⟩
        · exact after k.castSucc (by simpa using later)
        · rw [after k.succ (by change i.val < k.val+1; omega)]
          change k.val+1+remove = k.val+remove+1
          omega
  let q : SimplePath G s t := {
    edgeLength := size
    vertex := fun k => p.vertex (ix k)
    source_eq := by
      have eq0 : ix 0 = 0 := Fin.ext (before 0 (Nat.zero_le _))
      rw [eq0,p.source_eq]
    target_eq := by
      have last : ix (Fin.last size) = Fin.last p.edgeLength := by
        apply Fin.ext
        rw [after _ (by change i.val < size; omega)]
        change size+remove = p.edgeLength
        dsimp only [size]
        have hj := j.isLt
        dsimp [remove]
        omega
      rw [last,p.target_eq]
    injective := by
      intro a b equal
      have eq := congrArg Fin.val (p.injective equal)
      apply Fin.ext
      by_cases x : a.val ≤ i.val <;> by_cases y : b.val ≤ i.val
      · rw [before a x,before b y] at eq
        exact eq
      · rw [before a x,after b (not_le.mp y)] at eq
        omega
      · rw [after a (not_le.mp x),before b y] at eq
        omega
      · rw [after a (not_le.mp x),after b (not_le.mp y)] at eq
        omega
    adjacent := by
      intro k
      rcases actual k with ⟨l,x,y⟩ | ⟨x,y⟩
      · rw [x,y]
        exact p.adjacent l
      · rw [x,y]
        exact adj }
  refine ⟨q,?_,?_⟩
  · dsimp [q,size,remove]
    have hj := j.isLt
    omega
  · intro e he
    obtain ⟨l,rfl⟩ := (q.mem_edges e).mp he
    change w (p.vertex (ix l.castSucc),p.vertex (ix l.succ)) < c
    rcases actual l with ⟨k,x,y⟩ | ⟨x,y⟩
    · rw [x,y]
      exact thin _ (p.edgeAt_mem_edges k)
    · rw [x,y]
      exact shortcut

private def hamiltonCutoff (n : ℕ) : ℝ≥0 := ((n-2 : ℕ) : ℝ≥0)⁻¹

private theorem light_required_length {n : ℕ} (large : 4 ≤ n) {G : Digraph (Fin n)}
    {w : Fin n × Fin n → ℝ≥0} {s t : Fin n} (demand : (s,t) ∈ edgeThresholdDemands G w)
    (p : SimplePath G s t) (light : ∀ e ∈ p.edges, w e < hamiltonCutoff n) : p.edgeLength = n-1 := by
  have pBound : p.edgeLength < n := by simpa only [Fintype.card_fin] using p.edgeLength_lt_card
  have needed := (isFractionalEdgeCut_iff G w _).mp (isFractionalEdgeCut_thresholdDemands G w) s t demand p
  by_contra! short
  have length : p.edgeLength ≤ n-2 := by omega
  have hasEdges : p.edges.Nonempty := by
    by_contra absent
    rw [Finset.not_nonempty_iff_eq_empty] at absent
    simp [SimplePath.edgeWeight,absent] at needed
  obtain ⟨e,he⟩ := hasEdges
  have estimate : p.edgeWeight w < ∑ _a ∈ p.edges, hamiltonCutoff n :=
    Finset.sum_lt_sum (fun a ha => (light a ha).le) ⟨e,he,light e he⟩
  have degree : (p.edges.card : ℝ≥0) ≤ (n-2 : ℕ) := by rw [p.card_edges]; exact_mod_cast length
  have nonzero : ((n-2 : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (show n-2 ≠ 0 by omega)
  have cap : (∑ _a ∈ p.edges, hamiltonCutoff n) ≤ 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,hamiltonCutoff]
    exact (mul_le_mul_of_nonneg_right degree bot_le).trans_eq (mul_inv_cancel₀ nonzero)
  exact (not_lt_of_ge needed) (estimate.trans_le cap)

private theorem same_light_required_edges {n : ℕ} (large : 4 ≤ n) {G : Digraph (Fin n)}
    {w : Fin n × Fin n → ℝ≥0} {s t u : Fin n} (p : SimplePath G s t) (q : SimplePath G s u)
    (pt : (s,t) ∈ edgeThresholdDemands G w) (qt : (s,u) ∈ edgeThresholdDemands G w)
    (pl : ∀ e ∈ p.edges, w e < hamiltonCutoff n) (ql : ∀ e ∈ q.edges, w e < hamiltonCutoff n) :
    p.edges = q.edges := by
  have hp := light_required_length large pt p pl
  have hq := light_required_length large qt q ql
  obtain ⟨d,v,v0,vd,iv,av⟩ := p
  obtain ⟨f,z,z0,zf,iz,az⟩ := q
  change d = n-1 at hp
  change f = n-1 at hq
  have same : f = d := hq.trans hp.symm
  clear hq
  subst f
  have card : d+1=n := by omega
  have vv : Function.Bijective v := (Fintype.bijective_iff_injective_and_card _).mpr ⟨iv,by simpa using card⟩
  have zz : Function.Bijective z := (Fintype.bijective_iff_injective_and_card _).mpr ⟨iz,by simpa using card⟩
  let positions := (Equiv.ofBijective z zz).trans (Equiv.ofBijective v vv).symm
  have aligned (a : Fin (d+1)) : v (positions a) = z a := (Equiv.ofBijective v vv).apply_symm_apply (z a)
  have zero : positions 0 = 0 := iv ((aligned 0).trans (z0.trans v0.symm))
  have step (a : Fin d) : (positions a.succ).val ≤ (positions a.castSucc).val+1 := by
    by_contra! jump
    have edge : G.Adj (v (positions a.castSucc)) (v (positions a.succ)) := by
      rw [aligned,aligned]
      exact az a
    have light : w (v (positions a.castSucc),v (positions a.succ)) < hamiltonCutoff n := by
      rw [aligned,aligned]
      exact ql _ ((⟨d,z,z0,zf,iz,az⟩ : SimplePath G s u).edgeAt_mem_edges a)
    obtain ⟨short,smaller,thin⟩ := shortcut_light (⟨d,v,v0,vd,iv,av⟩ : SimplePath G s t)
      (positions a.castSucc) (positions a.succ) jump edge w (hamiltonCutoff n) pl light
    have exactLength := light_required_length large pt short thin
    change short.edgeLength < d at smaller
    omega
  have bounded (a : Fin (d+1)) : (positions a).val ≤ a.val := by
    refine Fin.induction ?_ ?_ a
    · rw [zero]
    · intro b previous
      have h := step b
      simpa only [Fin.val_castSucc,Fin.val_succ] using h.trans (Nat.add_le_add_right previous 1)
  have sums : (∑ a : Fin (d+1), (positions a).val) = ∑ a : Fin (d+1), a.val :=
    positions.sum_comp Fin.val
  have position (a : Fin (d+1)) : positions a = a := by
    apply Fin.ext
    apply le_antisymm (bounded a)
    by_contra! tooLow
    have h := Finset.sum_lt_sum (fun b _ => bounded b) ⟨a,Finset.mem_univ a,tooLow⟩
    rw [sums] at h
    exact (lt_irrefl _) h
  have sameVertices : v = z := by
    funext a
    simpa only [position a] using aligned a
  change Finset.univ.image (fun a : Fin d => (v a.castSucc,v a.succ)) =
    Finset.univ.image (fun a : Fin d => (z a.castSucc,z a.succ))
  rw [sameVertices]

private theorem union_cut_cost {E : Type*} [DecidableEq E] (c : E → ℝ≥0) (A B : Finset E) :
    (∑ e ∈ A ∪ B, c e) ≤ (∑ e ∈ A, c e)+(∑ e ∈ B, c e) := by
  calc
    _ ≤ (∑ e ∈ A ∪ B, c e)+(∑ e ∈ A ∩ B, c e) := le_add_of_nonneg_right bot_le
    _ = _ := Finset.sum_union_inter

private theorem hit_requirements_in_pairs {E : Type*} [DecidableEq E] (U : Finset E)
    (requirements : List (Finset E)) (c w : E → ℝ≥0)
    (inside : ∀ R ∈ requirements, R ⊆ U)
    (weight : ∀ R ∈ requirements, R.Nonempty → 1 ≤ ∑ e ∈ R, w e) :
    ∃ X ⊆ U, (∀ R ∈ requirements, hitsIfNonempty X R) ∧
      (∑ e ∈ X, c e) ≤ (((requirements.length+1)/2 : ℕ) : ℝ≥0)*(∑ e ∈ U, c e*w e) := by
  match requirements with
  | [] => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | [first] =>
    obtain ⟨X,subset,hit,_,price⟩ := hit_two_sets U first ∅ c w
      (inside first (by simp)) (Finset.empty_subset _) (weight first (by simp)) (by simp)
    refine ⟨X,subset,?_,?_⟩
    · intro R found
      simpa only [List.mem_singleton.mp found] using hit
    · simpa using price
  | first::second::rest =>
    obtain ⟨X,early,hitFirst,hitSecond,headPrice⟩ := hit_two_sets U first second c w
      (inside first (by simp)) (inside second (by simp)) (weight first (by simp)) (weight second (by simp))
    obtain ⟨Y,late,hitRest,tailPrice⟩ := hit_requirements_in_pairs U rest c w
      (fun R h => inside R (by simp [h])) (fun R h => weight R (by simp [h]))
    refine ⟨X∪Y,Finset.union_subset early late,?_,?_⟩
    · intro R found occupied
      rcases List.mem_cons.mp found with rfl | found
      · obtain ⟨e,on,hit⟩ := hitFirst occupied
        exact ⟨e,on,Finset.mem_union_left _ hit⟩
      · rcases List.mem_cons.mp found with rfl | found
        · obtain ⟨e,on,hit⟩ := hitSecond occupied
          exact ⟨e,on,Finset.mem_union_left _ hit⟩
        · obtain ⟨e,on,hit⟩ := hitRest R found occupied
          exact ⟨e,on,Finset.mem_union_right _ hit⟩
    · have groups : ((first::second::rest).length+1)/2 = (rest.length+1)/2+1 := by
        simp only [List.length_cons]
        omega
      rw [groups,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (union_cut_cost c X Y).trans (add_le_add headPrice tailPrice)
termination_by requirements.length

/-- A path using only edges of weight below `1/(n-2)` is Hamiltonian
whenever it connects a threshold demand. Each source gives at most one
such path, and every two of them can be hit at fractional cost. -/
theorem efg_le_sub_two {n : ℕ} (large : 4 ≤ n) (W : ℝ≥0) : efg n W ≤ n-2 := by
  apply efg_le
  intro G w _
  classical
  let heavy := (graphEdges G).filter (fun e => hamiltonCutoff n ≤ w e)
  let light := graphEdges G \ heavy
  let present (s : Fin n) := ∃ t, ∃ p : SimplePath G s t, (s,t) ∈ edgeThresholdDemands G w ∧
    ∀ e ∈ p.edges, w e < hamiltonCutoff n
  let chosen (s : Fin n) (h : present s) : SimplePath G s (Classical.choose h) :=
    Classical.choose (Classical.choose_spec h)
  have demand (s : Fin n) (h : present s) : (s,Classical.choose h) ∈ edgeThresholdDemands G w :=
    (Classical.choose_spec (Classical.choose_spec h)).1
  have thin (s : Fin n) (h : present s) : ∀ e ∈ (chosen s h).edges, w e < hamiltonCutoff n :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  let required (s : Fin n) : Finset (Fin n × Fin n) := if h : present s then (chosen s h).edges else ∅
  let requirements := (List.finRange n).map required
  have heavySubset : heavy ⊆ graphEdges G := Finset.filter_subset _ _
  have requiredSubset (s : Fin n) : required s ⊆ light := by
    intro e he
    by_cases h : present s
    · simp only [required,dite_eq_left h] at he
      exact Finset.mem_sdiff.mpr ⟨(chosen s h).edges_subset_graphEdges he,
        fun large => (not_le_of_gt (thin s h e he)) (Finset.mem_filter.mp large).2⟩
    · simp [required,h] at he
  have requiredWeight (s : Fin n) (he : (required s).Nonempty) : 1 ≤ ∑ e ∈ required s, w e := by
    by_cases h : present s
    · have reaches := (isFractionalEdgeCut_iff G w _).mp (isFractionalEdgeCut_thresholdDemands G w)
        s (Classical.choose h) (demand s h) (chosen s h)
      simpa only [required,dite_eq_left h,SimplePath.edgeWeight] using reaches
    · simp [required,h] at he
  have memRequired (s : Fin n) : required s ∈ requirements := List.mem_map.mpr ⟨s,List.mem_finRange s,rfl⟩
  have requiredExact {s t : Fin n} (p : SimplePath G s t) (far : (s,t) ∈ edgeThresholdDemands G w)
      (thinP : ∀ e ∈ p.edges, w e < hamiltonCutoff n) : required s = p.edges := by
    have h : present s := ⟨t,p,far,thinP⟩
    simpa only [required,dite_eq_left h] using
      same_light_required_edges large (chosen s h) p (demand s h) far (thin s h) thinP
  refine ⟨by positivity,fun c => ?_⟩
  have subs : ∀ R ∈ requirements, R ⊆ light := by
    intro R hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact requiredSubset s
  have costs : ∀ R ∈ requirements, R.Nonempty → 1 ≤ ∑ e ∈ R, w e := by
    intro R hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact requiredWeight s
  obtain ⟨Y,yLight,hits,price⟩ := hit_requirements_in_pairs light requirements c w subs costs
  let X := heavy ∪ Y
  have actual : X ⊆ graphEdges G := Finset.union_subset heavySubset (yLight.trans Finset.sdiff_subset)
  refine ⟨X,actual,?_,?_⟩
  · intro s t far p
    by_cases found : ∃ e ∈ p.edges, e ∈ heavy
    · obtain ⟨e,on,member⟩ := found
      exact ⟨e,on,Finset.mem_union_left _ member⟩
    · have th : ∀ e ∈ p.edges, w e < hamiltonCutoff n := by
        intro e on
        exact lt_of_not_ge (fun high => found ⟨e,on,Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges on,high⟩⟩)
      have exactEdges := requiredExact p far th
      have occupied : (required s).Nonempty := by
        rw [exactEdges,← Finset.card_pos,p.card_edges,light_required_length large far p th]
        omega
      obtain ⟨e,on,member⟩ := hits (required s) (memRequired s) occupied
      exact ⟨e,exactEdges ▸ on,Finset.mem_union_right _ member⟩
  · let factor := ((n-2 : ℕ) : ℝ≥0)
    have nonzero : factor ≠ 0 := by
      change ((n-2 : ℕ) : ℝ≥0) ≠ 0
      exact_mod_cast (show n-2 ≠ 0 by omega)
    have heavyPaid : (∑ e ∈ heavy, c e) ≤ factor*(∑ e ∈ heavy, c e*w e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have enough : (1 : ℝ≥0) ≤ factor*w e := by
        rw [← mul_inv_cancel₀ nonzero]
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp he).2 bot_le
      calc
        c e = 1*c e := (one_mul _).symm
        _ ≤ (factor*w e)*c e := mul_le_mul_of_nonneg_right enough bot_le
        _ = _ := by ring
    have groups : ((requirements.length+1)/2 : ℕ) ≤ n-2 := by
      simp only [requirements,List.length_map,List.length_finRange]
      omega
    have lightPaid : (∑ e ∈ Y, c e) ≤ factor*(∑ e ∈ light, c e*w e) :=
      price.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr groups) bot_le)
    have partition : (∑ e ∈ light, c e*w e)+(∑ e ∈ heavy, c e*w e) = weightedEdgeCost G c w :=
      Finset.sum_sdiff heavySubset
    have total : edgeCutCost G c X ≤ factor*weightedEdgeCost G c w := by
      rw [edgeCutCost_eq_sum_of_subset G c actual,← partition,mul_add,add_comm (factor * (∑ e ∈ light, c e*w e))]
      exact (union_cut_cost c heavy Y).trans (add_le_add heavyPaid lightPaid)
    exact_mod_cast total

end

end DirectedFlowCutGap.ExactFlowCutGap
