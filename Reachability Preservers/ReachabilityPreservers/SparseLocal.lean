import ReachabilityPreservers.SparseRows
namespace ReachabilityPreservers.MDGC.Sparse
variable {V : Type*} [LinearOrder V]

theorem upper (x : Assignment V) (i : Item V) (a : Addr) (c : Sep.Atom) (t : Tree V)
    (h : ok x (block i a c t)) :
    x.level i a ≤ load (key i) (Sep.read x.gate c) (fill x.gate a t) := by
  induction t generalizing a c with
  | nil => simpa [block,ok,holds,eval,fill,load] using h
  | leaf g =>
    by_cases e : key i = g <;> simpa [block,ok,holds,eval,fill,load,e] using h
  | gate E q t j =>
    rw [block,ok_cons] at h
    have e : x.level i a ≤ x.level i (false::a) := by simpa [holds,eval] using h.1
    exact e.trans (j _ _ h.2)
  | fork l r j k =>
    rw [block,ok_cons,ok_cons,ok_append] at h
    rw [fill,load]
    refine le_min ?_ (le_trans ?_ (add_le_add (j _ _ h.2.2.1) (k _ _ h.2.2.2)))
    · simpa [holds,eval] using h.1
    simpa [holds,eval] using h.2.1

/-- Store all actual node loads with the same reversed addresses as fill. -/
def levels (x : Rates) (i : Item V) (a : Addr) (c : Sep.Atom) : Tree V → Rates
  | .nil => 0
  | .leaf g => combineRates (if key i = g then Sep.read x c else 0) 0 0
  | .gate _ _ t =>
    let l := levels x i (false::a) (some a) t
    combineRates (l []) l 0
  | .fork l r =>
    let u := levels x i (false::a) c l
    let v := levels x i (true::a) c r
    combineRates (min (Sep.read x c) (u []+v [])) u v

theorem root_eq (x : Rates) (i : Item V) (a : Addr) (c : Sep.Atom) (t : Tree V) :
    levels x i a c t [] = load (key i) (Sep.read x c) (fill x a t) := by
  induction t generalizing a c with
  | nil | leaf => rfl
  | gate E q t j => exact j (false::a) (some a)
  | fork l r j k => simp [levels,fill,load,j,k]

theorem left {x l r : Rates} {p : ℚ} {a : Addr}
    (h : ∀ b, x (b++a) = combineRates p l r b) :
    ∀ b, x (b++(false::a)) = l b := by
  intro b
  simpa [combineRates] using h (b++[false])

theorem right {x l r : Rates} {p : ℚ} {a : Addr}
    (h : ∀ b, x (b++a) = combineRates p l r b) :
    ∀ b, x (b++(true::a)) = r b := by
  intro b
  simpa [combineRates] using h (b++[true])

theorem tight (x : Assignment V) (i : Item V) (a : Addr) (c : Sep.Atom) (t : Tree V)
    (h : ∀ b, x.level i (b++a) = levels x.gate i a c t b) :
    ok x (block i a c t) := by
  have e : x.level i a = levels x.gate i a c t [] := h []
  induction t generalizing a c with
  | nil => simp [block,ok,holds,eval,e,levels]
  | leaf g => by_cases z : key i = g <;> simp [block,ok,holds,eval,e,levels,z]
  | gate E q t j =>
    simp only [levels] at h e
    have b := left h
    rw [block,ok_cons]
    refine ⟨?_,j _ _ b (b [])⟩
    have z := b []
    simp only [List.nil_append] at z
    simp [holds,eval,e,z]
  | fork l r j k =>
    simp only [levels] at h e
    have b := left h
    have d := right h
    rw [block,ok_cons,ok_cons,ok_append]
    refine ⟨?_,?_,j _ _ b (b []),k _ _ d (d [])⟩
    · simp [holds,eval,e]
    have z := b []
    have u := d []
    simp only [List.nil_append] at z u
    simp [holds,eval,e,z,u]
end ReachabilityPreservers.MDGC.Sparse
