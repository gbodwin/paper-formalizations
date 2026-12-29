import EpicFail.AlgorithmTwo

namespace EpicFail.Search
variable {α β V : Type*} {m n : ℕ}

/-- The second component counts inspected table entries. One inspection
checks a vertex or a graph adjacency. Finite-set operations have separate costs. -/
abbrev Meter (α : Type*) := α × ℕ

def scan (p : α → Bool) : List α → Meter (Option α)
  | [] => (none,0)
  | a::l => if p a then (some a,1) else
      let r := scan p l
      (r.1,r.2+1)

theorem scan_spec (p : α → Bool) (l : List α) :
    (scan p l).1 = l.find? p ∧ (scan p l).2 ≤ l.length := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan,List.find?_cons]
    cases p a <;> simp [ih.1,ih.2]

def gather (f : α → Meter (Option β)) : List α → Meter (List β)
  | [] => ([],0)
  | a::l =>
    let b := f a
    let t := gather f l
    (match b.1 with
     | none => t.1
     | some y => y::t.1,b.2+t.2)

theorem gather_spec {f : α → Meter (Option β)} {g : α → Option β}
    (spec : ∀ a, (f a).1 = g a ∧ (f a).2 ≤ m) (l : List α) :
    (gather f l).1 = l.filterMap g ∧ (gather f l).2 ≤ l.length*m := by
  induction l with
  | nil => simp [gather]
  | cons a l ih =>
    rw [gather,List.filterMap_cons,List.length_cons,Nat.succ_mul,add_comm _ m]
    exact ⟨by simp only [(spec a).1,ih.1]; cases g a <;> rfl,
      Nat.add_le_add (spec a).2 ih.2⟩

def firstHit (f : α → Meter (Option β)) : List α → Meter (Option β)
  | [] => (none,0)
  | a::l =>
    let b := f a
    match b.1 with
    | some y => (some y,b.2)
    | none => let t := firstHit f l
              (t.1,b.2+t.2)

theorem first_spec {f : α → Meter (Option β)} {g : α → Option β}
    (spec : ∀ a, (f a).1 = g a ∧ (f a).2 ≤ m) (l : List α) :
    (firstHit f l).1 = l.findSome? g ∧ (firstHit f l).2 ≤ l.length*m := by
  induction l with
  | nil => simp [firstHit]
  | cons a l ih =>
    simp only [firstHit,List.findSome?_cons,List.length_cons,Nat.succ_mul,add_comm _ m,(spec a).1]
    cases g a with
    | some y => exact ⟨rfl,(spec a).2.trans (Nat.le_add_right _ _)⟩
    | none => exact ⟨ih.1,Nat.add_le_add (spec a).2 ih.2⟩

variable [DecidableEq V]

def queryTable (T : Table V) (x : V) : Meter (Option (List V)) :=
  let r := scan (fun p => decide (p.1 = x)) T
  (r.1.map Prod.snd,r.2)

theorem query_spec (T : Table V) (x : V) :
    (queryTable T x).1 = lookup T x ∧ (queryTable T x).2 ≤ T.length :=
  ⟨congrArg (Option.map Prod.snd) (scan_spec _ T).1,(scan_spec _ T).2⟩

def stepC (J : Edges V) (T : Table V) (x : V) : Meter (Option (V × List V)) :=
  let r := queryTable T x
  match r.1 with
  | some l => (some (x,l),r.2)
  | none =>
    let s := scan (fun p => decide (s(x,p.1) ∈ J)) T
    (s.1.map (fun p => (x,p.1::p.2)),r.2+s.2)

theorem step_spec (J : Edges V) (T : Table V) (x : V) :
    (stepC J T x).1 = extend J T x ∧ (stepC J T x).2 ≤ 2*T.length := by
  simp only [stepC,extend,(query_spec T x).1,two_mul]
  cases lookup T x with
  | some l => exact ⟨rfl,(query_spec T x).2.trans (Nat.le_add_right _ _)⟩
  | none =>
    obtain ⟨eq,le⟩ := scan_spec (fun p => decide (s(x,p.1) ∈ J)) T
    exact ⟨by simp only [eq],Nat.add_le_add (query_spec T x).2 le⟩

def layers (J : Edges V) (xs : List V) (v : V) : ℕ → Meter (Table V)
  | 0 => ([(v,[])],0)
  | i+1 =>
    let prev := layers J xs v i
    let r := gather (stepC J prev.1) xs
    (r.1,prev.2+r.2)

def layerCost (n : ℕ) := n*(2*(n+1))

theorem layers_spec (J : Edges V) (xs : List V) (v : V) (i : ℕ) :
    (layers J xs v i).1 = table J xs v i ∧ (table J xs v i).length ≤ xs.length+1 ∧
      (layers J xs v i).2 ≤ i*layerCost xs.length := by
  induction i with
  | zero => simp [layers,table]
  | succ i ih =>
    obtain ⟨eq,le⟩ := gather_spec (step_spec J (table J xs v i)) xs
    simp only [layers,table,ih.1,eq,Nat.succ_mul]
    exact ⟨trivial,(List.length_filterMap_le _ _).trans (Nat.le_succ _),
      Nat.add_le_add ih.2.2 (le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih.2.1)))⟩

def bfsC (J : Edges V) (xs : List V) (x v : V) (t : ℕ) : Meter (Option (List V)) :=
  let T := layers J xs v (min t xs.length)
  let r := queryTable T.1 x
  (r.1,T.2+r.2)

def bfsCost (n : ℕ) := n*layerCost n + (n+1)
theorem bfs_spec (J : Edges V) (xs : List V) (x v : V) (t : ℕ) :
    (bfsC J xs x v t).1 = search J xs x v t ∧ (bfsC J xs x v t).2 ≤ bfsCost xs.length := by
  obtain ⟨eq,len,le⟩ := layers_spec J xs v (min t xs.length)
  simp only [bfsC,eq]
  exact ⟨(query_spec _ _).1,Nat.add_le_add (le.trans (Nat.mul_le_mul_right _ (min_le_right ..)))
    ((query_spec _ _).2.trans len)⟩

end EpicFail.Search
