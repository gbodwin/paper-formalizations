import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! A strict `3/2` total-weight bound gives an exact factor-one oracle when
all threshold paths have at most two arcs. The two-arc constraints share an
arc, unless a disjoint pair or three pairwise constraints already spend the
available total weight. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

private theorem pair_with {E : Type*} [DecidableEq E] {pair : Finset E} {center : E}
    (present : center ∈ pair) (two : pair.card = 2) : ∃ e, e ≠ center ∧ pair = {center,e} := by
  have one : (pair.erase center).card = 1 := by
    rw [Finset.card_erase_of_mem present,two]
  obtain ⟨e,single⟩ := Finset.card_eq_one.mp one
  have member : e ∈ pair.erase center := by simp [single]
  have full := Finset.insert_erase present
  rw [single] at full
  exact ⟨e,(Finset.mem_erase.mp member).1,full.symm⟩

private theorem pair_common {E : Type*} [DecidableEq E] (S : Finset E) (weight : E → ℝ)
    (nonneg : ∀ e, 0 ≤ weight e) (small : (∑ e ∈ S, weight e) < 3/2)
    {F : Set (Finset E)} (inhabited : F.Nonempty)
    (qualifies : ∀ P ∈ F, P ⊆ S ∧ P.card = 2 ∧ 1 ≤ ∑ e ∈ P, weight e) :
    ∃ a ∈ S, ∀ P ∈ F, a ∈ P := by
  classical
  have meet {P Q : Finset E} (p : P ∈ F) (q : Q ∈ F) : (P ∩ Q).Nonempty := by
    by_contra absent
    have separate : Disjoint P Q := Finset.disjoint_left.mpr fun e ep eq =>
      absent ⟨e,Finset.mem_inter.mpr ⟨ep,eq⟩⟩
    have mass : (∑ e ∈ P ∪ Q, weight e) ≤ ∑ e ∈ S, weight e :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset (qualifies P p).1 (qualifies Q q).1) (fun e _ _ => nonneg e)
    rw [Finset.sum_union separate] at mass
    linarith [(qualifies P p).2.2,(qualifies Q q).2.2]
  have forced {P : Finset E} {a b : E} (q : P ∈ F) (edge : ({a,b} : Finset E) ∈ F)
      (absent : a ∉ P) : b ∈ P := by
    obtain ⟨e,found⟩ := meet q edge
    obtain ⟨inP,inPair⟩ := Finset.mem_inter.mp found
    rcases Finset.mem_insert.mp inPair with rfl | one
    · exact (absent inP).elim
    · simpa using (Finset.mem_singleton.mp one) ▸ inP
  obtain ⟨P,p⟩ := inhabited
  obtain ⟨a,b,ab,shape⟩ := Finset.card_eq_two.mp (qualifies P p).2.1
  subst P
  have aS : a ∈ S := (qualifies _ p).1 (by simp)
  have bS : b ∈ S := (qualifies _ p).1 (by simp)
  by_cases aCommon : ∀ P ∈ F, a ∈ P
  · exact ⟨a,aS,aCommon⟩
  push Not at aCommon
  obtain ⟨Q,q,aAbsent⟩ := aCommon
  have bQ := forced q p aAbsent
  obtain ⟨c,cb,shape⟩ := pair_with bQ (qualifies Q q).2.1
  subst Q
  have ac : a ≠ c := by
    intro same
    exact aAbsent (by simp [same])
  have cS : c ∈ S := (qualifies _ q).1 (by simp)
  by_cases bCommon : ∀ P ∈ F, b ∈ P
  · exact ⟨b,bS,bCommon⟩
  push Not at bCommon
  obtain ⟨R,r,bAbsent⟩ := bCommon
  have p' : ({b,a} : Finset E) ∈ F := by rwa [Finset.pair_comm]
  have aR : a ∈ R := forced r p' bAbsent
  have cR : c ∈ R := forced r q bAbsent
  have subset : ({a,c} : Finset E) ⊆ R := by
    intro e member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact aR
    · exact cR
  have eq : R = {a,c} := (Finset.eq_of_subset_of_card_le subset (by
    rw [((qualifies R r).2.1),Finset.card_pair ac])).symm
  subst R
  have triple : ({a,b,c} : Finset E) ⊆ S := by
    intro e member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact aS
    · exact bS
    · exact cS
  have tripleMass : (∑ e ∈ ({a,b,c} : Finset E), weight e) ≤ ∑ e ∈ S, weight e :=
    Finset.sum_le_sum_of_subset_of_nonneg triple (fun e _ _ => nonneg e)
  have abMass : 1 ≤ weight a+weight b := by
    simpa [Finset.sum_insert,ab] using (qualifies _ p).2.2
  have bcMass : 1 ≤ weight b+weight c := by
    simpa [Finset.sum_insert,Ne.symm cb] using (qualifies _ q).2.2
  have acMass : 1 ≤ weight a+weight c := by
    simpa [Finset.sum_insert,ac] using (qualifies _ r).2.2
  have mass : weight a+weight b+weight c ≤ ∑ e ∈ S, weight e := by
    simpa [Finset.sum_insert,ab,ac,Ne.symm cb,add_assoc] using tripleMass
  linarith

private theorem factor_one_heavy {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (w : V × V → ℝ≥0) (budget : totalEdgeWeight G w < 2)
    {heavy : V × V} (real : heavy ∈ graphEdges G) (unit : 1 ≤ w heavy) :
    HasEdgeRoundingFactor G w 1 := by
  classical
  let X := (graphEdges G).filter fun e => 1 ≤ w e
  have arcs : X ⊆ graphEdges G := Finset.filter_subset ..
  have cut : IsIntegralEdgeCut G X (edgeThresholdDemands G w) := by
    intro s t demand p
    by_contra! missed
    have far := (coe_le_edgeDistance_iff G w s t 1).mp demand p
    have absent : heavy ∉ p.edges := fun edge => missed heavy edge (Finset.mem_filter.mpr ⟨real,unit⟩)
    have union : insert heavy p.edges ⊆ graphEdges G :=
      Finset.insert_subset_iff.mpr ⟨real,p.edges_subset_graphEdges⟩
    have weight : w heavy + p.edgeWeight w ≤ totalEdgeWeight G w := by
      have upper := Finset.sum_le_sum_of_subset union (f := w)
      rw [Finset.sum_insert absent] at upper
      exact upper
    have two : (2 : ℝ≥0) ≤ w heavy + p.edgeWeight w := by
      rw [← one_add_one_eq_two]
      exact add_le_add unit far
    exact (not_lt_of_ge (two.trans weight)) budget
  refine ⟨zero_le_one,fun c => ⟨X,arcs,cut,?_⟩⟩
  rw [one_mul,edgeCutCost_eq_sum_of_subset G c arcs]
  apply NNReal.coe_le_coe.mpr
  calc
    _ ≤ ∑ e ∈ X, c e * w e := Finset.sum_le_sum fun e included =>
      le_mul_of_one_le_right' (Finset.mem_filter.mp included).2
    _ ≤ _ := Finset.sum_le_sum_of_subset arcs

/-- All-cost factor one for weights with total below `3/2` when each
threshold path has at most two arcs. -/
theorem factor_one_of_short_threshold_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (w : V × V → ℝ≥0) (budget : totalEdgeWeight G w < 3/2)
    (short : ∀ {s t : V} (p : SimplePath G s t), 1 ≤ p.edgeWeight w → p.edges.card ≤ 2) :
    HasEdgeRoundingFactor G w 1 := by
  classical
  let S := graphEdges G
  by_cases heavy : ∃ e ∈ S, 1 ≤ w e
  · obtain ⟨e,mem,unit⟩ := heavy
    exact factor_one_heavy G w (budget.trans (by norm_num)) mem unit
  have light (e : V × V) (mem : e ∈ S) : w e < 1 := lt_of_not_ge fun bad => heavy ⟨e,mem,bad⟩
  let weight (e : V × V) : ℝ := (w e : ℝ)
  let F : Set (Finset (V × V)) := {P | P ⊆ S ∧ P.card = 2 ∧ 1 ≤ ∑ e ∈ P, weight e}
  have constrained {s t : V} (p : SimplePath G s t) (far : 1 ≤ p.edgeWeight w) : p.edges ∈ F := by
    have plen := short p far
    have exactly : p.edges.card = 2 := by
      by_contra no
      have small : p.edges.card ≤ 1 := by omega
      by_cases empty : p.edges.card = 0
      · rw [Finset.card_eq_zero] at empty
        simp [SimplePath.edgeWeight,empty] at far
      · have one : p.edges.card = 1 := by omega
        obtain ⟨e,single⟩ := Finset.card_eq_one.mp one
        have mem : e ∈ S := p.edges_subset_graphEdges (by simp [single])
        have large : 1 ≤ w e := by simpa [SimplePath.edgeWeight,single] using far
        exact (not_le_of_gt (light e mem)) large
    refine ⟨p.edges_subset_graphEdges,exactly,?_⟩
    simpa only [SimplePath.edgeWeight,NNReal.coe_sum,NNReal.coe_one] using
      (NNReal.coe_le_coe.mpr far)
  by_cases nonempty : F.Nonempty
  · have mass : (∑ e ∈ S, weight e) < 3/2 := by
      have h : (totalEdgeWeight G w : ℝ) < 3/2 := by exact_mod_cast budget
      simpa [S,weight,totalEdgeWeight,NNReal.coe_sum] using h
    obtain ⟨center,centerMem,common⟩ :=
      pair_common S weight (fun e => (w e).coe_nonneg) mass nonempty (fun _ p => p)
    let L := S.filter fun e => e ≠ center ∧ ({center,e} : Finset (V × V)) ∈ F
    have leaves : L ⊆ S := Finset.filter_subset ..
    have notLeaf : center ∉ L := by simp [L]
    have cutCenter : IsIntegralEdgeCut G {center} (edgeThresholdDemands G w) := by
      intro s t demand p
      exact ⟨center,common _ (constrained p ((coe_le_edgeDistance_iff G w s t 1).mp demand p)),by simp⟩
    have cutLeaves : IsIntegralEdgeCut G L (edgeThresholdDemands G w) := by
      intro s t demand p
      have good := constrained p ((coe_le_edgeDistance_iff G w s t 1).mp demand p)
      have pair : p.edges.card = 2 := good.2.1
      obtain ⟨other,distinct,shape⟩ := pair_with (common _ good) pair
      have member : other ∈ p.edges := by simp [shape]
      refine ⟨other,member,Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges member,distinct,?_⟩⟩
      rwa [shape] at good
    have centerOnly : ({center} : Finset (V × V)) ⊆ S := Finset.singleton_subset_iff.mpr centerMem
    refine ⟨zero_le_one,?_⟩
    intro c
    let price (e : V × V) : ℝ := (c e : ℝ)
    let C := ∑ e ∈ L, price e
    let a := weight center
    have weightNonneg : 0 ≤ a := (w center).coe_nonneg
    have slackNonneg : 0 ≤ 1-a := sub_nonneg.mpr (by exact_mod_cast (light center centerMem).le)
    have blend : a*price center+(1-a)*C ≤ (weightedEdgeCost G c w : ℝ) := by
      have payment (e : V × V) (member : e ∈ L) : price e*(1-a) ≤ price e*weight e := by
        obtain ⟨_,distinct,good⟩ := Finset.mem_filter.mp member
        have pairMass : 1 ≤ a+weight e := by
          simpa [a,Finset.sum_insert,Ne.symm distinct] using good.2.2
        exact mul_le_mul_of_nonneg_left (by linarith) (c e).coe_nonneg
      calc
        _ = price center*a + ∑ e ∈ L, price e*(1-a) := by rw [← Finset.sum_mul]; ring
        _ ≤ price center*a + ∑ e ∈ L, price e*weight e :=
          add_le_add (le_refl _) (Finset.sum_le_sum payment)
        _ = ∑ e ∈ insert center L, price e*weight e := by rw [Finset.sum_insert notLeaf]
        _ ≤ ∑ e ∈ S, price e*weight e := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨centerMem,leaves⟩) (fun _ _ _ => by positivity)
        _ = _ := by simp [S,price,weight,weightedEdgeCost,NNReal.coe_sum,NNReal.coe_mul]
    by_cases chooseCenter : price center ≤ C
    · refine ⟨{center},centerOnly,cutCenter,?_⟩
      rw [one_mul,edgeCutCost_eq_sum_of_subset G c centerOnly,Finset.sum_singleton]
      have h := mul_le_mul_of_nonneg_left chooseCenter slackNonneg
      change price center ≤ _
      linarith
    · refine ⟨L,leaves,cutLeaves,?_⟩
      rw [one_mul,edgeCutCost_eq_sum_of_subset G c leaves,NNReal.coe_sum]
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge chooseCenter) weightNonneg
      change C ≤ _
      linarith
  · refine ⟨zero_le_one,fun c => ⟨∅,Finset.empty_subset _,?_,by simp [edgeCutCost]⟩⟩
    intro s t demand p
    exact (nonempty ⟨p.edges,constrained p ((coe_le_edgeDistance_iff G w s t 1).mp demand p)⟩).elim

theorem efg_three_le_one {W : ℝ≥0} (small : W < 3/2) : efg 3 W ≤ 1 := by
  apply efg_le
  intro G w mass
  rw [Nat.cast_one]
  apply factor_one_of_short_threshold_paths G w (mass ▸ small)
  intro s t p _
  have length := p.edgeLength_lt_card
  rw [Fintype.card_fin] at length
  rw [p.card_edges]
  omega

private def cycleArcs : Finset (Fin 3 × Fin 3) := {(0,1),(1,2),(2,0)}

private def cycle : Digraph (Fin 3) where
  Adj s t := (s,t) ∈ cycleArcs

private theorem cycle_edges : graphEdges cycle = cycleArcs := by
  ext e
  exact mem_graphEdges _ _

private def via {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (first : cycle.Adj a b) (second : cycle.Adj b c) : SimplePath cycle a c where
  edgeLength := 2
  vertex := ![a,b,c]
  source_eq := rfl
  target_eq := rfl
  injective := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ab,Ne.symm ac,Ne.symm bc]
  adjacent := by
    intro i
    fin_cases i
    · exact first
    · exact second

private theorem via_edges {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (first : cycle.Adj a b) (second : cycle.Adj b c) :
    (via ab ac bc first second).edges = {(a,b),(b,c)} := by
  ext e
  simp only [SimplePath.mem_edges,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2),rfl⟩
    · exact ⟨(1 : Fin 2),rfl⟩

private theorem half_demand {a c : Fin 3} (different : a ≠ c) (noArc : ¬cycle.Adj a c) :
    (a,c) ∈ edgeThresholdDemands cycle (fun _ => 1/2) := by
  apply (coe_le_edgeDistance_iff cycle (fun _ => 1/2) a c 1).mpr
  intro p
  have long : 2 ≤ p.edgeLength := by
    by_contra! short
    rcases (show p.edgeLength = 0 ∨ p.edgeLength = 1 by omega) with zero | one
    · have ends : (0 : Fin (p.edgeLength+1)) = Fin.last p.edgeLength := Fin.ext (by simp [zero])
      exact different (p.source_eq.symm.trans ((congrArg p.vertex ends).trans p.target_eq))
    · let i : Fin p.edgeLength := ⟨0,by omega⟩
      have start : i.castSucc = 0 := Fin.ext rfl
      have finish : i.succ = Fin.last p.edgeLength := Fin.ext (by simp [i,one])
      have edge := p.adjacent i
      rw [start,finish,p.source_eq,p.target_eq] at edge
      exact noArc edge
  rw [SimplePath.edgeWeight,Finset.sum_const,p.card_edges,nsmul_eq_mul]
  have cast : (2 : ℝ≥0) ≤ p.edgeLength := by exact_mod_cast long
  linarith

/-- Three reverse pairs on a directed cycle of half-weight arcs force two
arcs in every threshold cut. Unit costs give an exact integer lower bound. -/
theorem two_le_efg_three_half : 2 ≤ efg 3 (3/2) := by
  let w : Fin 3 × Fin 3 → ℝ≥0 := fun _ => 1/2
  have mass : totalEdgeWeight cycle w = 3/2 := by
    rw [totalEdgeWeight,cycle_edges]
    norm_num [cycleArcs,w,Finset.sum_insert]
  obtain ⟨X,arcs,cut,cheap⟩ := (efg_bound 3 (3/2) cycle w mass).round (fun _ => 1)
  have hits {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (first : cycle.Adj a b) (second : cycle.Adj b c) (noArc : ¬cycle.Adj a c) :
      ∃ e ∈ X, e ∈ ({(a,b),(b,c)} : Finset (Fin 3 × Fin 3)) := by
    obtain ⟨e,member,selected⟩ := cut a c (half_demand ac noArc) (via ab ac bc first second)
    rw [via_edges] at member
    exact ⟨e,selected,member⟩
  have hit02 := hits (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
    (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs])
  have hit10 := hits (a:=1) (b:=2) (c:=0) (by decide) (by decide) (by decide)
    (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs])
  have hit21 := hits (a:=2) (b:=0) (c:=1) (by decide) (by decide) (by decide)
    (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs]) (by simp [cycle,cycleArcs])
  have two : 2 ≤ X.card := by
    by_contra! small
    have nonempty : 0 < X.card := by
      obtain ⟨e,member,_⟩ := hit02
      exact Finset.card_pos.mpr ⟨e,member⟩
    have one : X.card = 1 := by omega
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
    have common : z ∈ ({(0,1),(1,2)} : Finset (Fin 3 × Fin 3)) ∧
        z ∈ ({(1,2),(2,0)} : Finset (Fin 3 × Fin 3)) ∧
        z ∈ ({(2,0),(0,1)} : Finset (Fin 3 × Fin 3)) := by
      simpa only [Finset.mem_singleton,exists_eq_left] using And.intro hit02 (And.intro hit10 hit21)
    rcases z with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp at common
  rw [edgeCutCost_eq_sum_of_subset cycle _ arcs,Finset.sum_const,nsmul_eq_mul,mul_one] at cheap
  have objective : weightedEdgeCost cycle (fun _ => 1) w = 3/2 := by
    simpa only [weightedEdgeCost,totalEdgeWeight,one_mul] using mass
  rw [objective] at cheap
  by_contra! below
  have k : (efg 3 (3/2) : ℝ) ≤ 1 := by exact_mod_cast (show efg 3 (3/2) ≤ 1 by omega)
  have paid : (X.card : ℝ) ≤ (efg 3 (3/2) : ℝ) * (3/2) := by exact_mod_cast cheap
  have paidTwo : (2 : ℝ) ≤ X.card := by exact_mod_cast two
  linarith

/-- Tiny-edge preprocessing can strictly increase the exact total-weight
parameter even after each new weight is clipped to one. -/
theorem clipped_preprocessing_increases_exact_factor :
    ∃ (G : Digraph (Fin 3)) (w : Fin 3 × Fin 3 → ℝ≥0),
      totalEdgeWeight G w = 5/4 ∧
      totalEdgeWeight G (clippedWeight w) = 5/2 ∧
      efg 3 (totalEdgeWeight G w) < efg 3 (totalEdgeWeight G (clippedWeight w)) := by
  let w : Fin 3 × Fin 3 → ℝ≥0 := fun e => if e = (2,0) then 1/4 else 1/2
  have before : totalEdgeWeight cycle w = 5/4 := by
    rw [totalEdgeWeight,cycle_edges]
    norm_num [cycleArcs,w,Finset.sum_insert]
  have after : totalEdgeWeight cycle (clippedWeight w) = 5/2 := by
    rw [totalEdgeWeight,cycle_edges]
    have notHalf : ¬(1/2 : ℝ≥0) ≤ 1/6 := by
      exact_mod_cast (show ¬(1/2 : ℝ) ≤ 1/6 by norm_num)
    have notQuarter : ¬(1/4 : ℝ≥0) ≤ 1/6 := by
      exact_mod_cast (show ¬(1/4 : ℝ) ≤ 1/6 by norm_num)
    have halfSmall : (1/2 : ℝ≥0) ≤ 1 := by
      exact_mod_cast (show (1/2 : ℝ) ≤ 1 by norm_num)
    norm_num [cycleArcs,clippedWeight,TinyEdgePreprocessing.weight,Fintype.card_fin,w,Finset.sum_insert,
      notHalf,notQuarter,min_eq_right halfSmall]
  refine ⟨cycle,w,before,after,?_⟩
  rw [before,after]
  have small := efg_three_le_one (W:=5/4) (by norm_num)
  have order : (3/2 : ℝ≥0) ≤ 5/2 := by
    exact_mod_cast (show (3/2 : ℝ) ≤ 5/2 by norm_num)
  have increase := efg_mono_weight (n:=3) (by norm_num) order
  exact small.trans_lt (lt_of_lt_of_le (by decide : 1 < 2) (two_le_efg_three_half.trans increase))

end
end DirectedFlowCutGap.ExactFlowCutGap
