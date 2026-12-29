import ReachabilityPreservers.ExpansionCount

namespace ReachabilityPreservers.MDGC.Sep
variable {V : Type*} [LinearOrder V]

/-- None denotes the unit root. A list records terms with multiplicity. -/
abbrev Atom := Option Addr
def read (x : Rates) : Atom → ℚ
  | none => 1
  | some a => x a

def value (x : Rates) (w : List Atom) := (w.map (read x)).sum

structure Hit where
  score : ℚ
  form : List Atom
  pass : Rates
  visits : ℕ

def scan (g : Label V) (x : Rates) (a : Addr) (c : Atom) : Tree V → Hit
  | .nil => ⟨0,[],0,1⟩
  | .leaf u => if g = u then ⟨read x c,[c],0,1⟩ else ⟨0,[],0,1⟩
  | .gate _ _ t =>
    let s := scan g x (false::a) (some a) t
    ⟨s.score,s.form,combineRates 0 s.pass 0,s.visits+1⟩
  | .fork l r =>
    let u := scan g x (false::a) c l
    let v := scan g x (true::a) c r
    let n := u.visits+v.visits+1
    if read x c ≤ u.score+v.score then ⟨read x c,[c],0,n⟩
    else ⟨u.score+v.score,u.form++v.form,combineRates 1 u.pass v.pass,n⟩

structure Correct (g : Label V) (x : Rates) (a : Addr) (c : Atom) (t : Tree V)
    (s : Hit) : Prop where
  visits : s.visits = size t
  length : s.form.length ≤ size t
  member : s.pass ∈ cuts t
  load_eq : s.score = load g (read x c) (fill x a t)
  exact_at : value x s.form = s.score
  form_eq : ∀ y, value y s.form = support g s.pass (read y c) (fill y a t)

theorem scanned (g : Label V) (x : Rates) (a : Addr) (c : Atom) (t : Tree V) :
    Correct g x a c t (scan g x a c t) := by
  induction t generalizing a c with
  | nil => constructor <;> simp [size,scan,cuts,fill,load,value,support]
  | leaf u =>
    by_cases e : g = u <;> constructor <;> simp [size,scan,cuts,fill,load,value,support,e]
  | gate E q t i =>
    have b := i (false::a) (some a)
    rw [scan]
    refine ⟨congrArg (·+1) b.visits,b.length.trans (Nat.le_succ _),
      List.mem_map.mpr ⟨_,b.member,rfl⟩,b.load_eq,b.exact_at,?_⟩
    intro y
    simp only [fill,support,descendL]
    exact b.form_eq y
  | fork l r i j =>
    have b := i (false::a) c
    have d := j (true::a) c
    rw [scan]
    split
    next h =>
      refine ⟨?_,?_,List.mem_cons_self,?_,?_,?_⟩
      · simp only [b.visits,d.visits,size]
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · rw [fill,load,← b.load_eq,← d.load_eq,min_eq_left h]
      · simp [value]
      intro y; simp [value,fill,support]
    next h =>
      refine ⟨?_,?_,List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(_, _),List.mem_product.mpr ⟨b.member,d.member⟩,rfl⟩),?_,?_,?_⟩
      · simp only [b.visits,d.visits,size]
      · dsimp only;rw [List.length_append]
        exact (Nat.add_le_add b.length d.length).trans (Nat.le_succ _)
      · rw [fill,load,← b.load_eq,← d.load_eq,min_eq_right (le_of_not_ge h)]
      · simp only [value,List.map_append,List.sum_append]
        exact congrArg₂ (·+·) b.exact_at d.exact_at
      intro y
      simp only [fill,support,combineNil,clip1,sub_self,zero_mul,zero_add,one_mul,
        descendL,descendR,value,List.map_append,List.sum_append]
      exact congrArg₂ (·+·) (b.form_eq y) (d.form_eq y)
end ReachabilityPreservers.MDGC.Sep
