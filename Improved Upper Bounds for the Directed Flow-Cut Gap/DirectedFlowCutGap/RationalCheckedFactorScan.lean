import DirectedFlowCutGap.RationalCheckedCorridorOracleWire

/-! Try positive factors in increasing order. The result carries the first
successful parameter and the sum of the reported fees up to that point.
No universal factor or test of a universal factor is executed. -/
namespace DirectedFlowCutGap.RationalCheckedFactorScan

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard)
open RationalCheckedCorridorOracle (cuts validate cuts_complete validate_iff cuts_sound_of_success)
open RationalCheckedCorridorOracleWire (Oracle)
open ExactFlowCutGap (efg efg_round_atMost efg_le_path_length)

private def scan {β : Type} (trial : ℕ → Option β × ℕ) : ℕ → Option (ℕ × β) × ℕ
  | 0 => (none,0)
  | t+1 =>
    let earlier := scan trial t
    match earlier.1 with
    | some _ => earlier
    | none =>
      let attempt := trial (t+1)
      (attempt.1.map (fun x => (t+1,x)),earlier.2+attempt.2)

private theorem scan_some {β : Type} (trial : ℕ → Option β × ℕ) (t : ℕ) {a : ℕ} {x : β}
    (ok : (scan trial t).1 = some (a,x)) :
    0 < a ∧ a ≤ t ∧ (trial a).1 = some x ∧ ∀ j, 0 < j → j < a → (trial j).1 = none := by
  have empty (r : ℕ) (miss : (scan trial r).1 = none) :
      ∀ j, 0 < j → j ≤ r → (trial j).1 = none := by
    induction r with
    | zero => intro j pos le; omega
    | succ r ih =>
      rw [scan] at miss
      cases earlier : (scan trial r).1 with
      | some y => simp [earlier] at miss
      | none =>
        simp only [earlier,Option.map_eq_none_iff] at miss
        intro j pos le
        rcases le.eq_or_lt with rfl | less
        · exact miss
        · exact ih earlier j pos (Nat.le_of_lt_succ less)
  induction t with
  | zero => cases ok
  | succ t ih =>
    rw [scan] at ok
    cases earlier : (scan trial t).1 with
    | some y =>
      simp only [earlier] at ok
      obtain ⟨pos,bound,hit,minimal⟩ := ih (earlier.trans ok)
      exact ⟨pos,bound.trans t.le_succ,hit,minimal⟩
    | none =>
      simp only [earlier] at ok
      obtain ⟨y,hit,h⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.succ_pos _,le_rfl,hit,fun j pos less =>
        empty t earlier j pos (Nat.le_of_lt_succ less)⟩

private theorem scan_hit {β : Type} (trial : ℕ → Option β × ℕ) (t : ℕ)
    {j : ℕ} (positive : 0 < j) (bound : j ≤ t) {y : β} (hit : (trial j).1 = some y) :
    ∃ a x, (scan trial t).1 = some (a,x) ∧ a ≤ j := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases bound.eq_or_lt with rfl | prior
    · cases seen : (scan trial t).1 with
      | none => exact ⟨t+1,y,by simp [scan,seen,hit],le_rfl⟩
      | some pair =>
        obtain ⟨a,x⟩ := pair
        exact ⟨a,x,by simp [scan,seen],(scan_some trial t seen).2.1.trans t.le_succ⟩
    · obtain ⟨a,x,seen,le⟩ := ih (Nat.le_of_lt_succ prior)
      exact ⟨a,x,by simp [scan,seen],le⟩

private theorem scan_paid {β : Type} (trial : ℕ → Option β × ℕ) (t : ℕ) (limit : ℕ → ℕ)
    (paid : ∀ a, 0 < a → a ≤ t → (trial a).2 ≤ limit a) :
    (scan trial t).2 ≤ ∑ i ∈ Finset.range t, limit (i+1) := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    have prev := ih (fun a pos small => paid a pos (small.trans t.le_succ))
    rw [scan,Finset.sum_range_succ]
    cases earlier : (scan trial t).1 with
    | none => exact Nat.add_le_add prev (paid _ (Nat.succ_pos _) le_rfl)
    | some _ => exact prev.trans (Nat.le_add_right ..)

def trial {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ) (oracle : Oracle) (a : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  cuts A w a m (oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a))

def run {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ) (oracle : Oracle) :
    Option (ℕ × List (Finset (Edge n))) × ℕ :=
  scan (trial A w m oracle) n

theorem run_sound {n m a : ℕ} (positive : 0 < m) (A : Adjacency n) (w : Weights n)
    (oracle : Oracle) {L : List (Finset (Edge n))}
    (ok : (run A w m oracle).1 = some (a,L)) :
    0 < a ∧ a ≤ n ∧ (∀ j, 0 < j → j < a → (trial A w m oracle j).1 = none) ∧
    0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  obtain ⟨pos,bound,hit,minimal⟩ := scan_some (trial A w m oracle) n ok
  exact ⟨pos,bound,minimal,cuts_sound_of_success (pos.trans_le bound) positive A w pos bound _ hit⟩

theorem run_complete {n j m : ℕ} (pos : 0 < j) (bound : j ≤ n)
    (A : Adjacency n) (w : Weights n) (oracle : Oracle)
    (passes : let B := corridorAdjacency A w j
              let q := processed (j*m) w
              ∀ c, validate B q (5*j) c (oracle n B q (5*j) c).1 = true) :
    ∃ a L, (run A w m oracle).1 = some (a,L) ∧ a ≤ j := by
  obtain ⟨L,hit⟩ := cuts_complete A w j m
    (oracle n (corridorAdjacency A w j) (processed (j*m) w) (5*j)) passes
  exact scan_hit (trial A w m oracle) n pos bound hit

def feeBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (m cap : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, RationalWeakFamily.factorRounds (n*((i+1)*m))
    (originalTotal (corridorAdjacency A w (i+1)) w) (5*(i+1))*cap

theorem run_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ)
    (oracle : Oracle) {cap : ℕ}
    (paid : ∀ a, 0 < a → a ≤ n → ∀ c,
      (oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a) c).2 ≤ cap) :
    (run A w m oracle).2 ≤ feeBudget A w m cap :=
  scan_paid (trial A w m oracle) n
    (fun a => RationalWeakFamily.factorRounds (n*(a*m)) (originalTotal (corridorAdjacency A w a) w)
      (5*a)*cap) (fun a pos le => RationalCheckedCorridorOracle.cuts_paid A w a m _ (paid a pos le))

/-- This implementation charges one oracle call. Its internal cut search is exhaustive. -/
def exhaustive : Oracle := fun _ B q _ c => (RationalExactEdgeOracle.run B q c,1)

theorem exhaustive_hits {n j m : ℕ} (pos : 0 < j) (bound : j ≤ n)
    (A : Adjacency n) (w : Weights n)
    (cert : HasEdgeRoundingFactor (graph (corridorAdjacency A w j))
      (weights (processed (j*m) w)) ((5*j : ℕ) : ℝ)) :
    ∃ a L, (run A w m exhaustive).1 = some (a,L) ∧ a ≤ j := by
  apply run_complete pos bound
  intro B q c
  apply (validate_iff ..).mpr
  have typed : HasEdgeRoundingFactor (graph B) (weights q) (((5*j : ℕ) : ℚ≥0) : ℝ) := by
    simpa only [NNRat.cast_natCast] using cert
  exact RationalExactEdgeOracle.run_spec B q c _ typed

/-- Every positive dimension has a successful trial. A rounded-up fifth of
the path bound suffices, independently of the original mass. -/
theorem exhaustive_total {n : ℕ} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) (m : ℕ) :
    ∃ a L, (run A w m exhaustive).1 = some (a,L) ∧ a ≤ max 1 ((n-1+4)/5) := by
  let j := max 1 ((n-1+4)/5)
  have pos : 0 < j := by unfold j; omega
  have bound : j ≤ n := by unfold j; omega
  apply exhaustive_hits pos bound
  let B := corridorAdjacency A w j
  let q := processed (j*m) w
  let W := totalEdgeWeight (graph B) (weights q)
  have cert := efg_round_atMost vertices (graph B) (weights q) (W := W) le_rfl
  have fits : efg n W ≤ 5*j := (efg_le_path_length n W).trans (by unfold j; omega)
  refine ⟨by positivity,fun c => ?_⟩
  obtain ⟨X,actual,hit,price⟩ := cert.round c
  exact ⟨X,actual,hit,price.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast fits) (NNReal.coe_nonneg _))⟩

/-- The clipped test is only a sufficient hypothesis in this theorem.
The algorithm runs without this test or an input value of efg. -/
theorem exhaustive_original {n m : ℕ} (vertices : 2 ≤ n) (positive : 0 < m)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (accepted : clippedGuard A w (efg n (totalEdgeWeight (graph A) (weights w))) m = true) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ a L, (run A w m exhaustive).1 = some (a,L) ∧ a ≤ f ∧
      0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (f : ℝ) * (weights w e : ℝ) := by
  let f := efg n (totalEdgeWeight (graph A) (weights w))
  have enough : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalTunableEdgeFamily.originalTotal_value]
    exact_mod_cast unit
  have pos : 0 < f := ExactFlowCutGap.efg_pos_of_big_budget vertices enough
  have bound : f ≤ n := (efg_le_path_length n _).trans (Nat.sub_le ..)
  have cert := RationalQuadraticCorridorGuard.clippedGuard_factor_of_upper
    vertices positive A w unit le_rfl accepted
  obtain ⟨a,L,ok,small⟩ := exhaustive_hits pos bound A w cert
  obtain ⟨_,_,_,nonempty,short,valid,marginal⟩ := run_sound positive A w exhaustive ok
  refine ⟨a,L,ok,small,nonempty,short,valid,fun e => (marginal e).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small)
    (by norm_num)) (NNReal.coe_nonneg _)

end DirectedFlowCutGap.RationalCheckedFactorScan
