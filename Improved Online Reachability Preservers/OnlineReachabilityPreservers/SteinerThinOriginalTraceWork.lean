import OnlineReachabilityPreservers.SteinerComplete
import OnlineReachabilityPreservers.SteinerThinStandaloneWork

/-! Classify arbitrary arrivals and handle repeated thin requests in the standalone word evaluator. -/

namespace OnlineReachabilityPreservers

private abbrev ThinArrivalRows (n : ℕ) := List (Fin n × Fin n)
private abbrev ThinArrivalGraph (n : ℕ) := {rows : ThinArrivalRows n // rows.Nodup}

/-- The admitted trace keeps each non-self thin request at its first occurrence. -/
def thinStandaloneArrivals {n : ℕ} (G : Arcs (Fin n)) (τ : ℕ) (requests : ThinArrivalRows n) : ThinArrivalRows n :=
  distinctNonselfTrace (requests.filter fun d => decide ((reachInterval G d).card≤τ))

private def thinArrivalStep {n : ℕ} (graph : ThinArrivalGraph n) (τ : ℕ)
    (kept : ThinArrivalRows n × ℕ) (d : Fin n × Fin n) : ThinArrivalRows n × ℕ :=
  let interval := demandIntervalRowsWithWordWork graph d n
  let count := interval.1.vertices.val.length
  let scanned := memScanWithWordWork d kept.1
  let next := if count≤τ then
    if d.1=d.2 ∨ scanned.1=true then kept.1 else kept.1++[d]
    else kept.1
  (next,kept.2+interval.2+count+scanned.2+kept.1.length+8)

/-- Charge interval construction, the thin comparison, and the scan for repeats. -/
def thinStandaloneArrivalsWithWordWork {n : ℕ} (graph : ThinArrivalGraph n) (τ : ℕ)
    (requests : ThinArrivalRows n) : ThinArrivalRows n × ℕ :=
  requests.foldl (thinArrivalStep graph τ) ([],0)

/-- The admission clock charges the interval computation and the quadratic list scans. -/
def thinStandaloneArrivalsWorkBound (n m p : ℕ) : ℕ :=
  p*(demandIntervalRowsWordBudget n m+n+9)+3*p^2

private theorem thinArrivalStep_thin_exact {n : ℕ} (graph : ThinArrivalGraph n) (d : Fin n × Fin n) :
    let interval := demandIntervalRowsWithWordWork graph d n
    interval.1.vertices.val.length=(reachInterval graph.val.toFinset d).card ∧
      interval.1.vertices.val.length≤n ∧ interval.2≤demandIntervalRowsWordBudget n graph.val.length := by
  obtain ⟨vertices,_,size,_,work⟩ := demandIntervalRowsWithWordWork_spec graph d
  have length := congrArg Finset.card vertices
  change (demandIntervalRowsWithWordWork graph d (Fintype.card (Fin n))).1.vertices.val.length=
    (reachInterval graph.val.toFinset d).card at length
  simpa only [Fintype.card_fin] using And.intro length (And.intro size work)

private theorem thinStandaloneArrivals_append_one {n : ℕ} (G : Arcs (Fin n)) (τ : ℕ)
    (D : ThinArrivalRows n) (d : Fin n × Fin n) :
    thinStandaloneArrivals G τ (D++[d]) =
      if (reachInterval G d).card≤τ then
        if d.1=d.2 ∨ d∈thinStandaloneArrivals G τ D then thinStandaloneArrivals G τ D
        else thinStandaloneArrivals G τ D++[d]
      else thinStandaloneArrivals G τ D := by
  unfold thinStandaloneArrivals
  rw [List.filter_append]
  by_cases fits : (reachInterval G d).card≤τ
  · rw [ite_eq_left fits]
    simp only [List.filter_cons,decide_eq_true fits,List.filter_nil,ite_true,distinctNonselfTrace,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  · rw [ite_eq_right fits]
    simp only [List.filter_cons,decide_eq_false fits,List.filter_nil,Bool.false_eq_true,ite_false,List.append_nil]

/-- The charged admission pass returns the exact eligible trace and its retained length. -/
theorem thinStandaloneArrivalsWithWordWork_spec {n : ℕ} (graph : ThinArrivalGraph n) (τ : ℕ)
    (D : ThinArrivalRows n) :
    let out := thinStandaloneArrivalsWithWordWork graph τ D
    out.1=thinStandaloneArrivals graph.val.toFinset τ D ∧ out.1.length≤D.length ∧
      out.2≤thinStandaloneArrivalsWorkBound n graph.val.length D.length := by
  induction D using List.reverseRecOn with
  | nil => simp [thinStandaloneArrivalsWithWordWork,thinStandaloneArrivals,distinctNonselfTrace,thinStandaloneArrivalsWorkBound]
  | append_singleton D d ih =>
    let out := thinStandaloneArrivalsWithWordWork graph τ D
    let last := thinArrivalStep graph τ out d
    let interval := demandIntervalRowsWithWordWork graph d n
    let count := interval.1.vertices.val.length
    let scanned := memScanWithWordWork d out.1
    let B := demandIntervalRowsWordBudget n graph.val.length+n+9
    have step : thinStandaloneArrivalsWithWordWork graph τ (D++[d])=last := by
      simp only [thinStandaloneArrivalsWithWordWork,List.foldl_append,List.foldl_cons,List.foldl_nil,last,out]
    obtain ⟨prior,retained,spent⟩ := ih
    change out.1=thinStandaloneArrivals graph.val.toFinset τ D at prior
    obtain ⟨size,small,intervalWork⟩ := thinArrivalStep_thin_exact graph d
    obtain ⟨mem,scanWork⟩ := memScanWithWordWork_spec d out.1
    change out.2≤thinStandaloneArrivalsWorkBound n graph.val.length D.length at spent
    change count=(reachInterval graph.val.toFinset d).card at size
    change count≤n at small
    change interval.2≤demandIntervalRowsWordBudget n graph.val.length at intervalWork
    have membership : scanned.1=true ↔ d∈out.1 := by
      change (memScanWithWordWork d out.1).1=true ↔ d∈out.1
      rw [mem]
      simp only [decide_eq_true_eq]
    change out.1.length≤D.length at retained
    change scanned.2≤2*out.1.length+1 at scanWork
    have len : last.1.length≤D.length+1 := by
      change (if count≤τ then if d.1=d.2 ∨ scanned.1=true then out.1 else out.1++[d] else out.1).length≤_
      split
      · split
        · exact retained.trans (Nat.le_succ _)
        · simp only [List.length_append,List.length_singleton]
          exact Nat.succ_le_succ retained
      · exact retained.trans (Nat.le_succ _)
    have exactGraph : last.1=thinStandaloneArrivals graph.val.toFinset τ (D++[d]) := by
      rw [thinStandaloneArrivals_append_one]
      change (if count≤τ then if d.1=d.2 ∨ scanned.1=true then out.1 else out.1++[d] else out.1)=_
      simp only [size,membership,prior]
    have extra : interval.2+count+scanned.2+out.1.length+8≤B+3*D.length := by
      dsimp only [B]
      omega
    rw [step]
    refine ⟨exactGraph,by simpa only [List.length_append,List.length_singleton] using len,?_⟩
    change out.2+interval.2+count+scanned.2+out.1.length+8≤_
    simp only [List.length_append,List.length_singleton,thinStandaloneArrivalsWorkBound]
    change out.2+interval.2+count+scanned.2+out.1.length+8≤(D.length+1)*B+3*(D.length+1)^2
    change out.2≤D.length*B+3*D.length^2 at spent
    nlinarith only [spent,extra]

theorem mem_thinStandaloneArrivals {n : ℕ} {G : Arcs (Fin n)} {τ : ℕ} {D : ThinArrivalRows n} {d : Fin n × Fin n} :
    d∈thinStandaloneArrivals G τ D ↔ d∈D ∧ (reachInterval G d).card≤τ ∧ d.1≠d.2 := by
  simp only [thinStandaloneArrivals,mem_distinctNonselfTrace,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem thinStandaloneArrivals_prefix {n : ℕ} (G : Arcs (Fin n)) (τ : ℕ) {D E : ThinArrivalRows n} (part : D <+: E) :
    thinStandaloneArrivals G τ D <+: thinStandaloneArrivals G τ E := by
  obtain ⟨tail,rfl⟩ := part
  unfold thinStandaloneArrivals
  rw [List.filter_append]
  exact distinctNonselfTrace_prefix (List.prefix_append _ _)

/-- Run the same indexed sample on all admitted arrivals, charging both admission and service. -/
def thinRoundArbitraryTraceWithWordWork {n : ℕ} (graph : ThinArrivalGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card) (sample : ThinSample graph.val.toFinset)
    (requests : ThinArrivalRows n) : Arcs (Fin n) × ℕ :=
  let admitted := thinStandaloneArrivalsWithWordWork graph τ requests
  let served := thinRoundFromIndexedSampleWithWordWork graph τ index sample admitted.1
  (served.1,admitted.2+served.2)

/-- Use the original request count for both the admission and service allowances. -/
def thinRoundArbitraryTraceWorkBound (n m p : ℕ) : ℕ :=
  thinStandaloneArrivalsWorkBound n m p+11*m+4+steinerThinServiceWorkPolynomial n m p

private theorem thinStandaloneServiceWork_mono (n m : ℕ) :
    Monotone (steinerThinServiceWorkPolynomial n m) := by
  intro a b le
  unfold steinerThinServiceWorkPolynomial steinerThinIntervalWorkPolynomial steinerThinResidualRouteWorkPolynomial
    steinerStreamingThinWorkPolynomial
  gcongr

/-- The totalized preserver agrees with the exact thin controller and charges its recorded word operations. -/
theorem thinRoundArbitraryTraceWithWordWork_spec {n : ℕ} (graph : ThinArrivalGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card) (sample : ThinSample graph.val.toFinset)
    (D : ThinArrivalRows n) (feasible : ∀ d∈D,(reachInterval graph.val.toFinset d).card≤τ → Reach graph.val.toFinset d.1 d.2) :
    let G := graph.val.toFinset
    let out := thinRoundArbitraryTraceWithWordWork graph τ index sample D
    out.1=thinRoundRun G (thinRoundingFactor n τ) sample (thinStandaloneArrivals G τ D) ∧
      out.2≤thinRoundArbitraryTraceWorkBound n G.card D.length := by
  intro G out
  let admitted := thinStandaloneArrivalsWithWordWork graph τ D
  let served := thinRoundFromIndexedSampleWithWordWork graph τ index sample admitted.1
  obtain ⟨same,count,charge⟩ := thinStandaloneArrivalsWithWordWork_spec graph τ D
  have legal : ∀ d∈admitted.1,Reach G d.1 d.2 := by
    intro d present
    rw [same] at present
    obtain ⟨on,thin,_⟩ := mem_thinStandaloneArrivals.mp present
    exact feasible d on thin
  obtain ⟨graphEq,service⟩ := thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample admitted.1 legal
  change served.1=_ at graphEq
  rw [same] at graphEq
  refine ⟨graphEq,?_⟩
  have canonical : graph.val.length=G.card := (List.toFinset_card_of_nodup graph.property).symm
  rw [canonical] at charge
  change admitted.2≤thinStandaloneArrivalsWorkBound n G.card D.length at charge
  change served.2≤11*G.card+4+steinerThinServiceWorkPolynomial n G.card admitted.1.length at service
  have upper := service.trans (Nat.add_le_add_left (thinStandaloneServiceWork_mono n G.card count) _)
  change admitted.2+served.2≤_
  simpa only [thinRoundArbitraryTraceWorkBound,Nat.add_assoc] using Nat.add_le_add charge upper

/-- For arbitrary arrivals, retain reachability of every thin demand, with one unchanged sample on every prefix. -/
theorem theorem19_thin_preserver_arbitrary_arrivals {n : ℕ} (graph : ThinArrivalGraph n)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (Z : Arcs (Fin n)) (sub : Z⊆graph.val.toFinset) (τ : ℕ) (requests : ThinArrivalRows n)
    (feasible : ∀ d∈requests,(reachInterval graph.val.toFinset d).card≤τ → Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let run (sample : ThinSample G) (D : ThinArrivalRows n) := thinRoundArbitraryTraceWithWordWork graph τ index sample D
    let thin (D : ThinArrivalRows n) := D.filter fun d => decide ((reachInterval G d).card≤τ)
    (∀ sample D, D <+: requests → (run sample D).1⊆G ∧ Preserves G (run sample D).1 (thin D) ∧
      (run sample D).2≤thinRoundArbitraryTraceWorkBound n G.card D.length) ∧
    (∀ sample D E, D <+: E → E <+: requests → (run sample D).1⊆(run sample E).1) ∧
    thinMean G (fun sample => (run sample requests).1)≤
      ((thinRoundingFactor n τ : ℝ)*((G.card.log2 : ℝ)+2)+1)*Z.card := by
  intro G run thin
  let factor := thinRoundingFactor n τ
  let pick := thinStandaloneArrivals G τ
  have legal {D : ThinArrivalRows n} (part : D <+: requests) :
      ∀ d∈D,(reachInterval G d).card≤τ → Reach G d.1 d.2 :=
    fun d on fits => reach_mono sub (feasible d (part.subset on) fits)
  have selected {D : ThinArrivalRows n} (part : D <+: requests) : ∀ d∈pick D,Reach G d.1 d.2 := by
    intro d present
    obtain ⟨on,fits,_⟩ := mem_thinStandaloneArrivals.mp present
    exact legal part d on fits
  have exactRun (sample : ThinSample G) (D : ThinArrivalRows n) (part : D <+: requests) :
      (run sample D).1=thinRoundRun G factor sample (pick D) :=
    (thinRoundArbitraryTraceWithWordWork_spec graph τ index sample D (legal part)).1
  constructor
  · intro sample D part
    have clock := (thinRoundArbitraryTraceWithWordWork_spec graph τ index sample D (legal part)).2
    obtain ⟨within,served⟩ := thinRoundRun_correct G factor sample (pick D) (selected part)
    refine ⟨(exactRun sample D part).symm ▸ within, ?_,clock⟩
    intro d present
    have on : d∈D := (List.mem_filter.mp present).1
    have fits : (reachInterval G d).card≤τ := of_decide_eq_true (List.mem_filter.mp present).2
    rw [exactRun sample D part]
    by_cases same : d.1=d.2
    · have diagonal (H : Arcs (Fin n)) : Reach H d.1 d.2 := same ▸ Relation.ReflTransGen.refl
      exact ⟨fun _ => diagonal G,fun _ => diagonal _⟩
    · exact served d (mem_thinStandaloneArrivals.mpr ⟨on,fits,same⟩)
  constructor
  · intro sample D E grows part
    rw [exactRun sample D (grows.trans part),exactRun sample E part]
    exact thinRoundRun_prefix G factor sample (thinStandaloneArrivals_prefix G τ grows) (selected part)
  · have distinct : (pick requests).Nodup := distinctNonselfTrace_nodup _
    have fits : ∀ d∈pick requests,(reachInterval G d).card≤τ :=
      fun _ on => (mem_thinStandaloneArrivals.mp on).2.1
    have nonself : ∀ d∈pick requests,d.1≠d.2 := fun _ on => (mem_thinStandaloneArrivals.mp on).2.2
    have compare : ∀ d∈pick requests,Reach Z d.1 d.2 :=
      fun d on => feasible d (mem_thinStandaloneArrivals.mp on).1 (fits d on)
    have rate := thinRoundRun_competitive G Z sub τ (pick requests) distinct fits nonself compare
    simpa only [exactRun _ requests List.prefix_rfl,Fintype.card_fin,factor] using rate

end OnlineReachabilityPreservers
