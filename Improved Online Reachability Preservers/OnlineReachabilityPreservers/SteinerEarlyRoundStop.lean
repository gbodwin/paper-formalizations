import OnlineReachabilityPreservers.SteinerEarlyPersistentRound

/-! Stop the active chronological replay at the first permanent miss. -/

namespace OnlineReachabilityPreservers

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The active replay returns its purchases and leaves later demands pending after a miss. -/
structure EarlyPersistentReplayResult (V : Type*) where
  purchases : List (Arcs V)
  missed : Bool
  pending : List (V × V)

/-- Run chronological states until the first miss or the end of the pending stream. -/
def earlyPersistentRoundReplayUntilMiss (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h) :
    List (V × V) → Arcs V → List (V × V) → EarlyPersistentReplayResult V
  | _,_,[] => ⟨[],false,[]⟩
  | past,prior,arrival::rest =>
    let updated := earlyPersistentRoundStep G h (past++[arrival]) samples (false,prior)
    if updated.1 then ⟨[updated.2],true,rest⟩
    else
      let later := earlyPersistentRoundReplayUntilMiss G h samples (past++[arrival]) updated.2 rest
      { later with purchases := updated.2::later.purchases }

/-- The remaining demands are precisely the untouched suffix after the emitted purchases. -/
theorem earlyPersistentRoundReplayUntilMiss_pending (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (past : List (V × V)) (prior : Arcs V) (arrivals : List (V × V)) :
    let out := earlyPersistentRoundReplayUntilMiss G h samples past prior arrivals
    out.pending = arrivals.drop out.purchases.length ∧ out.purchases.length + out.pending.length = arrivals.length := by
  induction arrivals generalizing past prior with
  | nil => simp [earlyPersistentRoundReplayUntilMiss]
  | cons arrival rest ih =>
    simp only [earlyPersistentRoundReplayUntilMiss]
    split
    · simp [Nat.add_comm]
    · simp only [List.length_cons,List.drop_succ_cons]
      obtain ⟨suffix,length⟩ := ih (past++[arrival]) (earlyPersistentRoundStep G h (past++[arrival]) samples (false,prior)).2
      exact ⟨suffix,by omega⟩

/-- The active replay consumes the entire pending stream if no permanent miss occurs. -/
theorem earlyPersistentRoundReplayUntilMiss_consumed (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (past : List (V × V)) (prior : Arcs V) (arrivals : List (V × V)) :
    let out := earlyPersistentRoundReplayUntilMiss G h samples past prior arrivals
    out.missed = false → out.pending = [] := by
  induction arrivals generalizing past prior with
  | nil => simp [earlyPersistentRoundReplayUntilMiss]
  | cons arrival rest ih =>
    simp only [earlyPersistentRoundReplayUntilMiss]
    split
    · simp
    · exact ih (past++[arrival]) _

/-- A permanent fallback keeps the original graph after every later arrival. -/
theorem earlyPersistentRoundReplayFrom_permanent (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (past future : List (V × V)) :
    earlyPersistentRoundReplayFrom G h samples past (true,G) future = List.replicate future.length G := by
  induction future generalizing past with
  | nil => rfl
  | cons arrival rest ih =>
    simp only [earlyPersistentRoundReplayFrom,earlyPersistentRoundStep,ite_true,ih,List.length_cons]
    rfl

/-- A miss in the active state buys the original graph and makes the fallback permanent. -/
theorem earlyPersistentRoundStep_active_miss (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (past : List (V × V)) (prior : Arcs V)
    (miss : (earlyPersistentRoundStep G h past samples (false,prior)).1 = true) :
    earlyPersistentRoundStep G h past samples (false,prior) = (true,G) := by
  by_cases missing : earlyRoundMiss G h past samples
  · simp [earlyPersistentRoundStep,missing]
  · simp [earlyPersistentRoundStep,missing] at miss

/-- Joining the stopped active replay to permanent fallback recovers the complete chronological trace. -/
theorem earlyPersistentRoundReplayUntilMiss_eq (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (past : List (V × V)) (prior : Arcs V) (arrivals : List (V × V)) :
    let out := earlyPersistentRoundReplayUntilMiss G h samples past prior arrivals
    out.purchases ++ (if out.missed then List.replicate out.pending.length G else []) =
      earlyPersistentRoundReplayFrom G h samples past (false,prior) arrivals := by
  induction arrivals generalizing past prior with
  | nil => rfl
  | cons arrival rest ih =>
    let D := past++[arrival]
    let advanced := earlyPersistentRoundStep G h D samples (false,prior)
    let following := earlyPersistentRoundReplayUntilMiss G h samples D advanced.2 rest
    let out : EarlyPersistentReplayResult V :=
      if advanced.1 then ⟨[advanced.2],true,rest⟩ else { following with purchases := advanced.2::following.purchases }
    change out.purchases ++ (if out.missed then List.replicate out.pending.length G else []) =
      advanced.2::earlyPersistentRoundReplayFrom G h samples D advanced rest
    by_cases miss : advanced.1 = true
    · have permanent : advanced = (true,G) := earlyPersistentRoundStep_active_miss G h samples D prior miss
      simp only [out,ite_eq_left miss,permanent,ite_true,List.singleton_append,earlyPersistentRoundReplayFrom_permanent]
    · have keep : advanced.1 = false := Bool.eq_false_of_not_eq_true miss
      have active : advanced = (false,advanced.2) := Prod.ext keep rfl
      have tail := ih D advanced.2
      change following.purchases ++ (if following.missed then List.replicate following.pending.length G else []) =
        earlyPersistentRoundReplayFrom G h samples D (false,advanced.2) rest at tail
      have same := congrArg (fun state => earlyPersistentRoundReplayFrom G h samples D state rest) active
      simpa only [out,ite_eq_right miss,List.cons_append,same] using congrArg (List.cons advanced.2) tail

/-- Active replay followed by the original-graph fallback realizes the original early algorithm at every prefix. -/
theorem earlyPersistentRoundReplayUntilMiss_prefixes (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (arrivals : List (V × V)) :
    let out := earlyPersistentRoundReplayUntilMiss G h samples [] ∅ arrivals
    (∅ : Arcs V)::(out.purchases++(if out.missed then List.replicate out.pending.length G else [])) =
      arrivals.inits.map (fun history => earlyRoundedGraph G h history samples) := by
  dsimp only
  rw [earlyPersistentRoundReplayUntilMiss_eq]
  exact earlyPersistentRoundReplay_eq G h samples arrivals

end OnlineReachabilityPreservers
