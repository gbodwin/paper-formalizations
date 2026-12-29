import EpicFail.Boundary

/-! List implementation of §7. Each charged step is a constant-sized
comparison-RAM action, including a bounded number of pointer reads and
cons operations. Paths are persistent lists. Membership uses linear scans.
The second component is a cost certificate, not part of the output. -/
namespace EpicFail.Work
open Search
variable {V α : Type*} {m n : ℕ}

/-- Count all inspections including the unsuccessful end test. -/
def contains [DecidableEq α] (x : α) : List α → Meter Bool
  | [] => (false,1)
  | y::l => if x = y then (true,1) else
      let z := contains x l
      (z.1,z.2+1)

theorem contains_spec [DecidableEq α] (x : α) (L : List α) :
    (contains x L).1 = decide (x ∈ L) ∧ (contains x L).2 ≤ L.length+1 := by
  induction L with
  | nil => simp [contains]
  | cons y L ih =>
    by_cases e : x = y
    · simp [contains,e]
    · simp [contains,e,ih.1,ih.2]

def find (p : α → Meter Bool) : List α → Meter (Option α)
  | [] => (none,1)
  | a::l =>
    let b := p a
    if b.1 then (some a,b.2+1) else
      let r := find p l
      (r.1,b.2+1+r.2)

theorem find_spec {p : α → Meter Bool} {q : α → Bool}
    (hp : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ m) (l : List α) :
    (find p l).1 = l.find? q ∧ (find p l).2 ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simp [find]
  | cons a l ih =>
    simp only [find,List.find?_cons,List.length_cons,Nat.succ_mul,(hp a).1]
    have hv := (hp a).2
    cases q a with
    | false => exact ⟨ih.1,by simp only [Bool.false_eq_true,↓reduceIte]; omega⟩
    | true => exact ⟨rfl,by simp only [↓reduceIte]; omega⟩

abbrev Test (V : Type*) := Sym2 V → Meter Bool

def Represents (p : Test V) (J : Edges V) [DecidableEq V] (b : ℕ) :=
  ∀ e, (p e).1 = decide (e ∈ J) ∧ (p e).2 ≤ b

variable [DecidableEq V] {J : Edges V} {p : Test V} {b : ℕ}

/-- No set subtraction or set oracle. A restored edge cannot be the
direct edge of a short-path query. -/
def available (A L : List (Sym2 V)) (except : Option (Sym2 V)) (d e : Sym2 V) : Meter Bool :=
  let g := contains e A
  let f := contains e L
  let ok := match except with
    | none => g.1 && !f.1
    | some a => g.1 && (!f.1 || decide (e = a)) && decide (e ≠ d)
  (ok,g.2+f.2+1)

def accessCost (m : ℕ) := (m+1)+(m+1)+1

theorem available_spec {A L : List (Sym2 V)} (ha : A.length ≤ m) (hl : L.length ≤ m)
    (x v : V) (o : Option (Sym2 V)) :
    Represents (available A L o s(x,v)) (match o with
      | none => A.toFinset \ L.toFinset
      | some a => retry A.toFinset L.toFinset x v a) (accessCost m) := by
  intro e
  obtain ⟨ep,bp⟩ := contains_spec e A
  obtain ⟨eq,bq⟩ := contains_spec e L
  constructor
  · cases o with
    | none => simp [available,ep,eq]
    | some a =>
      apply Bool.eq_iff_iff.mpr
      simp [available,retry,ep,eq]
      grind
  · simp only [available,accessCost]; omega

def step (p : Test V) (T : Table V) (x : V) : Meter (Option (V × List V)) :=
  let r := queryTable T x
  match r.1 with
  | some l => (some (x,l),r.2+2)
  | none =>
    let s := find (fun z => p s(x,z.1)) T
    (s.1.map (fun z => (x,z.1::z.2)),r.2+2+s.2)

def rowCost (n b : ℕ) := (n+1)+2+((n+1)*(b+1)+1)

theorem step_spec (hp : Represents p J b) {T : Table V} (h : T.length ≤ n+1) (x : V) :
    (step p T x).1 = extend J T x ∧ (step p T x).2 ≤ rowCost n b := by
  obtain ⟨eq,le⟩ := query_spec T x
  obtain ⟨eq',le'⟩ := find_spec (p := fun z : V × List V => p s(x,z.1))
    (q := fun z => decide (s(x,z.1) ∈ J)) (fun z => hp _) T
  have a := le.trans h
  have d := le'.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1)
  simp only [step,extend,eq,rowCost]
  cases lookup T x with
  | some l => exact ⟨rfl,by dsimp; omega⟩
  | none => exact ⟨by simp only [eq'], Nat.add_le_add (by omega) d⟩

def layers (p : Test V) (xs : List V) (v : V) : ℕ → Meter (Table V)
  | 0 => ([(v,[])],1)
  | i+1 =>
    let prev := layers p xs v i
    let r := gather (step p prev.1) xs
    (r.1,prev.2+(r.2+1))

def layerCost (n b : ℕ) := n*rowCost n b+1

theorem layers_spec (hp : Represents p J b) (xs : List V) (v : V) (i : ℕ) :
    (layers p xs v i).1 = table J xs v i ∧
    (layers p xs v i).2 ≤ 1+i*layerCost xs.length b := by
  induction i with
  | zero => simp [layers,table]
  | succ i ih =>
    obtain ⟨eq,le⟩ := gather_spec (step_spec hp (Search.layers_spec J xs v i).2.1) xs
    simp only [layers,table,ih.1,eq,Nat.succ_mul,← Nat.add_assoc]
    exact ⟨trivial,by unfold layerCost at *; omega⟩

def bfs (p : Test V) (xs : List V) (x v : V) (t : ℕ) : Meter (Option (List V)) :=
  let r := layers p xs v (min t xs.length)
  let z := queryTable r.1 x
  (z.1,r.2+z.2+xs.length+2)

def bfsCost (n m : ℕ) := 1+n*layerCost n (accessCost m)+(n+1)+n+2

theorem bfs_spec (hp : Represents p J (accessCost m)) (xs : List V) (x v : V) (t : ℕ) :
    (bfs p xs x v t).1 = search J xs x v t ∧ (bfs p xs x v t).2 ≤ bfsCost xs.length m := by
  obtain ⟨eq,le⟩ := layers_spec hp xs v (min t xs.length)
  obtain ⟨eq',le'⟩ := query_spec (table J xs v (min t xs.length)) x
  have cap := le'.trans (Search.layers_spec J xs v _).2.1
  have up := le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right t xs.length)) 1)
  simp only [bfs,search,eq,eq',bfsCost]
  exact ⟨trivial,by omega⟩

end EpicFail.Work
