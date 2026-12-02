import OnlineReachabilityPreservers.OnlineSharp
import OnlineReachabilityPreservers.SteinerUnarySccSourceMachine

/-! Exact output and cumulative native work for the deterministic SCC-lifted prefix algorithms. -/

namespace OnlineReachabilityPreservers

private abbrev SccNativeRows (n : ℕ) := List (Fin n × Fin n)
private abbrev SccNativeWord := List SteinerGraphSeedStartSymbol

private theorem sccNativeGraph_length {n : ℕ} (graph : SccNativeRows n) :
    (steinerUnarySccConnectorGraphWord graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length := by
  change (steinerUnaryOriginalLateGraph graph).length=_
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
  simp only [encodeSteinerUnaryAllVertexCandidates,encodeSteinerUnaryCutRowStream,List.length_append,
    List.length_replicate,List.length_cons,List.length_map]
  omega

private theorem sccNativeFramed_length {n : ℕ} (graph : SccNativeRows n) :
    (encodeSteinerUnarySccCondensation graph []).length=(steinerUnarySccConnectorGraphWord graph).length+1 := by
  change (steinerUnaryOriginalLateGraph graph++[steinerGraphSeedEarlyDivider]).length=_
  simp only [List.length_append,List.length_singleton]
  rfl

private theorem sccNativePrefix_width {n : ℕ} (graph demands : SccNativeRows n) (i : ℕ) :
    (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream (demands.take i)).length≤
      3*(n+graph.length+demands.length+2)^2 := by
  let size := n+graph.length+demands.length+2
  let first := demands.take i
  have nLe : n≤size := by dsimp only [size]; omega
  have rowsLe : graph.length+first.length≤size := by
    have prefixLength := List.length_take_le' i demands
    dsimp only [first,size] at *
    omega
  have header : n+2≤size := by dsimp only [size]; omega
  have positive : 1≤size := by dsimp only [size]; omega
  have counts : 2*n*(graph.length+first.length)≤(2*size)*size :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 nLe) rowsLe
  have square : size≤size*size := by simpa only [one_mul] using Nat.mul_le_mul_right size positive
  rw [sccNativeFramed_length,sccNativeGraph_length]
  calc
    _ ≤ n+2+2*n*(graph.length+first.length) := by
      have arcs := steinerUnaryCutRowStream_length_le graph
      have queries := steinerUnaryCutRowStream_length_le first
      rw [Nat.mul_add]
      change n+1+(encodeSteinerUnaryCutRowStream graph).length+1+(encodeSteinerUnaryCutRowStream first).length≤_
      omega
    _ ≤ size+(2*size)*size := Nat.add_le_add header counts
    _ ≤ size*size+(2*size)*size := Nat.add_le_add_right square _
    _ = 3*size^2 := by ring

private theorem sccNativeClock_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a≤p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

/-- The exact sum counts one run for the empty prefix and one after every arrival. -/
noncomputable def steinerUnarySccPreserverTraceTicks {n : ℕ} (backward : Bool)
    (graph demands : SccNativeRows n) (suffix : SccNativeWord) : ℕ :=
  ∑ i ∈ Finset.range (demands.length+1), (steinerUnarySccPreserverMachine_run backward graph (demands.take i) suffix).steps

/-- The source-restricted scan has the same prefix schedule, in its original orientation. -/
noncomputable def steinerUnarySccSourceTraceTicks {n : ℕ} (graph demands : SccNativeRows n)
    (suffix : SccNativeWord) : ℕ :=
  ∑ i ∈ Finset.range (demands.length+1), (steinerUnarySccSourceMachine_run graph (demands.take i) suffix).steps

/-- Compose the per-run polynomial with the unary input width and the number of reveals. -/
noncomputable def steinerUnarySccTraceClock (clock : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X+Polynomial.C 1)*clock.comp (Polynomial.C 3*Polynomial.X^2)

private theorem sccNativeTrace_budget (clock : Polynomial ℕ) (ticks : ℕ→ℕ) (count size : ℕ) (fits : count≤size)
    (bounded : ∀ i, ticks i≤clock.eval (3*size^2)) :
    (∑ i ∈ Finset.range (count+1), ticks i)≤(steinerUnarySccTraceClock clock).eval size := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (count+1), clock.eval (3*size^2) :=
      Finset.sum_le_sum fun i _ => bounded i
    _ = (count+1)*clock.eval (3*size^2) := by simp
    _ ≤ (size+1)*clock.eval (3*size^2) := Nat.mul_le_mul_right _ (Nat.succ_le_succ fits)
    _ = _ := by
      simp only [steinerUnarySccTraceClock,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_add,
        Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

/-- Both native prefix scans take polynomially many transitions in the original counts. -/
theorem steinerUnarySccNativeTraceTicks_polynomial {n : ℕ} (backward : Bool) (graph demands : SccNativeRows n)
    (suffix : SccNativeWord) :
    let size := n+graph.length+demands.length+2
    steinerUnarySccPreserverTraceTicks backward graph demands suffix≤
      (steinerUnarySccTraceClock steinerUnarySccPreserverClock).eval size ∧
    steinerUnarySccSourceTraceTicks graph demands suffix≤(steinerUnarySccTraceClock steinerUnarySccSourceClock).eval size := by
  intro size
  have fit : demands.length≤size := by dsimp only [size]; omega
  constructor
  · unfold steinerUnarySccPreserverTraceTicks
    refine sccNativeTrace_budget steinerUnarySccPreserverClock _ demands.length size fit fun i => ?_
    exact (steinerUnarySccPreserverMachine_run backward graph (demands.take i) suffix).steps_le_m.trans
      (sccNativeClock_mono _ (sccNativePrefix_width graph demands i))
  · unfold steinerUnarySccSourceTraceTicks
    refine sccNativeTrace_budget steinerUnarySccSourceClock _ demands.length size fit fun i => ?_
    have width := sccNativePrefix_width graph demands i
    rw [sccNativeFramed_length] at width
    refine (steinerUnarySccSourceMachine_run graph (demands.take i) suffix).steps_le_m.trans
      (sccNativeClock_mono _ ?_)
    change (steinerUnarySccConnectorGraphWord graph).length+(encodeSteinerUnaryCutRowStream (demands.take i)).length≤
      3*(n+graph.length+demands.length+2)^2
    omega

/-- Tape seventy contains exactly the native graph rows used in Theorems 1 and 2. -/
theorem steinerUnarySccForwardFinal_output {n : ℕ} (graph demands : SccNativeRows n) (suffix : SccNativeWord) :
    let rows := steinerUnarySccPreserverRows false graph demands
    (steinerUnarySccPreserverFinal false graph demands suffix).stk 70=encodeSteinerUnaryCutRowStream rows ∧
      rows.toFinset=sinkPreserver graph.toFinset demands := by
  exact ⟨rfl,steinerUnarySccPreserverRows_toFinset false graph demands⟩

/-- The transposed worker returns source-restricted graph rows in the original directions on tape seventy. -/
theorem steinerUnarySccSourceFinal_output {n : ℕ} (graph demands : SccNativeRows n) (suffix : SccNativeWord) :
    let rows := steinerUnarySccSourceRows graph demands
    let lower := steinerUnarySccPreserverFinal false (graph.map Prod.swap) (demands.map Prod.swap) suffix
    let out := steinerUnarySccSourceHalted (steinerUnarySccConnectorGraphWord graph) lower.stk (encodeSteinerUnaryCutRowStream rows)
    out.stk 70=encodeSteinerUnaryCutRowStream rows ∧ rows.toFinset=sourcePreserver graph.toFinset demands := by
  exact ⟨rfl,steinerUnarySccSourceRows_toFinset graph demands⟩

/-- The native forward output has Theorem 1's sharp exponent rates on every revealed prefix. -/
theorem theorem1_native_scc_limiting {α : ℝ} (ha : α ∈ Set.Ioo (7/10 : ℝ) (701/1000))
    (root : onlineCubic α=0) :
    ∃ ε : ℕ → ℝ, (∀ n,0≤ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∃ K>0, ∀ (n : ℕ) (graph : SccNativeRows n),
        (∀ D E : SccNativeRows n, D <+: E →
          (steinerUnarySccPreserverRows false graph D).toFinset⊆(steinerUnarySccPreserverRows false graph E).toFinset) ∧
        ∀ D : SccNativeRows n,
          let H := (steinerUnarySccPreserverRows false graph D).toFinset
          let a := (2+α)/(3+α)
          let e := ε n
          H⊆graph.toFinset ∧ Preserves graph.toFinset H D ∧
            (H.card : ℝ)≤K*((n : ℝ)+(n : ℝ)^(a+e)*(D.length : ℝ)^(2/(3+α))+
              (n : ℝ)^(2-2*α+e)*(D.length : ℝ)^α) := by
  obtain ⟨ε,nonnegative,vanishes,K,positive,upper⟩ := theorem1_limiting_rate ha root
  refine ⟨ε,nonnegative,vanishes,K,positive,?_⟩
  intro n graph
  have exactGraph (D : SccNativeRows n) :
      (steinerUnarySccPreserverRows false graph D).toFinset=sinkPreserver graph.toFinset D :=
    steinerUnarySccPreserverRows_toFinset false graph D
  simpa only [exactGraph,Fintype.card_fin] using upper (Fin n) graph.toFinset

/-- The same returned graph also satisfies the rounded rate stated in Theorem 1. -/
theorem theorem1_native_scc_rounded :
    ∃ K>0, ∀ (n : ℕ) (graph D : SccNativeRows n),
      let H := (steinerUnarySccPreserverRows false graph D).toFinset
      H⊆graph.toFinset ∧ Preserves graph.toFinset H D ∧
        (H.card : ℝ)≤K*((n : ℝ)+(n : ℝ)^(18/25 : ℝ)*(D.length : ℝ)^(14/25 : ℝ)+
          (n : ℝ)^(3/5 : ℝ)*(D.length : ℝ)^(7/10 : ℝ)) := by
  obtain ⟨K,positive,upper⟩ := theorem1_rounded
  refine ⟨K,positive,?_⟩
  intro n graph D
  have exactGraph :
      (steinerUnarySccPreserverRows false graph D).toFinset=sinkPreserver graph.toFinset D :=
    steinerUnarySccPreserverRows_toFinset false graph D
  simpa only [exactGraph,Fintype.card_fin] using (upper (Fin n) graph.toFinset).2 D

/-- Theorem 2 for the sink-restricted edges returned on the forward output tape. -/
theorem theorem2_native_scc_sinks {n : ℕ} (graph D : SccNativeRows n) (S : Finset (Fin n))
    (sinks : ∀ d∈D,d.2∈S) :
    let H := (steinerUnarySccPreserverRows false graph D).toFinset
    H⊆graph.toFinset ∧ Preserves graph.toFinset H D ∧
      (H.card : ℝ)≤3*(n:ℝ)+Real.sqrt (2*(n:ℝ)*D.length*S.card) := by
  intro H
  have exactGraph : H=sinkPreserver graph.toFinset D := steinerUnarySccPreserverRows_toFinset false graph D
  simpa only [exactGraph,Fintype.card_fin] using theorem2_sinks graph.toFinset D S sinks

/-- Theorem 2 for the source-restricted edges returned in original directions. -/
theorem theorem2_native_scc_sources {n : ℕ} (graph D : SccNativeRows n) (S : Finset (Fin n))
    (sources : ∀ d∈D,d.1∈S) :
    let H := (steinerUnarySccSourceRows graph D).toFinset
    H⊆graph.toFinset ∧ Preserves graph.toFinset H D ∧
      (H.card : ℝ)≤3*(n:ℝ)+Real.sqrt (2*(n:ℝ)*D.length*S.card) := by
  intro H
  have exactGraph : H=sourcePreserver graph.toFinset D := steinerUnarySccSourceRows_toFinset graph D
  simpa only [exactGraph,Fintype.card_fin] using theorem2_sources graph.toFinset D S sources

end OnlineReachabilityPreservers
