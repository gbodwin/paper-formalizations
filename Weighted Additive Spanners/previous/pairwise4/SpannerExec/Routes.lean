import SpannerExec.Network
open Finset
namespace WA.Exec

structure Route (V : Type) where
  cost : ℚ
  edges : Ed V

abbrev Table (V : Type) := List (V × Route V)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
    {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}

def vertices (V : Type) [LinearOrder V] [Fintype V] := (univ : Finset V).sort (· ≤ ·)

def emptyRoute (V : Type) : Route V := ⟨0,∅⟩

def extend (N : Network V) (x z : V) (r : Route V) : Route V :=
  ⟨N.w s(x,z) + r.cost, insert s(x,z) r.edges⟩

def choices (N : Network V) (F : Ed V) (y x : V) (T : Table V) : List (Route V) :=
  (if x = y then [emptyRoute V] else []) ++
    T.filterMap fun p =>
      if s(x,p.1) ∈ F then some (extend N x p.1 p.2) else none

def rows (N : Network V) (F : Ed V) (y : V) : ℕ → Table V
  | 0 => []
  | k+1 =>
    let T := rows N F y k
    (vertices V).filterMap fun x =>
      (least Route.cost (choices N F y x T)).map (fun r => (x,r))

def lookup (T : Table V) (x : V) : Option (Route V) :=
  least Route.cost (T.filterMap fun p => if p.1 = x then some p.2 else none)

def shortest (N : Network V) (F : Ed V) (x y : V) :=
  lookup (rows N F y (Fintype.card V)) x

variable {r : Route V} {T : Table V}

omit [Fintype V] in
theorem choice_iff : r ∈ choices N F y x T ↔
    (x = y ∧ r = emptyRoute V) ∨
    ∃ z p, (z,p) ∈ T ∧ s(x,z) ∈ F ∧ extend N x z p = r := by
  unfold choices
  rw [List.mem_append]
  apply or_congr
  · split <;> simp_all
  rw [List.mem_filterMap]
  simp [Prod.exists,ite_eq_iff]

theorem row_iff : (x,r) ∈ rows N F y (k+1) ↔
    least Route.cost (choices N F y x (rows N F y k)) = some r := by
  rw [rows,List.mem_filterMap]
  constructor
  · rintro ⟨z,_,eq⟩
    obtain ⟨p,h,e⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h
  intro e
  exact ⟨x,by simp [vertices],by simp [e]⟩

omit [Fintype V] in
theorem look_mem (h : lookup T x = some r) : (x,r) ∈ T := by
  obtain ⟨⟨z,p⟩,mem,e⟩ := List.mem_filterMap.mp (least_mem h)
  simp [ite_eq_iff] at e
  obtain ⟨rfl,rfl⟩ := e
  exact mem

omit [Fintype V] in
theorem look_le (h : (x,r) ∈ T) :
    ∃ p, lookup T x = some p ∧ p.cost ≤ r.cost := by
  apply least_le
  exact List.mem_filterMap.mpr ⟨(x,r),h,by simp⟩

theorem soundRows (sub : F ⊆ N.E) (hr : (x,r) ∈ rows N F y k) :
    ∃ Z, Path N.real F x y (r.cost:ℝ) 0 r.edges Z := by
  induction k generalizing x r with
  | zero => simp [rows] at hr
  | succ k ih =>
    rcases choice_iff.mp (least_mem (row_iff.mp hr)) with ⟨rfl,rfl⟩|⟨z,p,h,e,rfl⟩
    · simp only [emptyRoute,Rat.cast_zero]
      exact ⟨_,.nil _⟩
    obtain ⟨Y,q⟩ := ih h
    have step := Path.step (sub e) q
    simp only [miss,e,↓reduceIte,zero_add] at step
    simp only [extend,Rat.cast_add]
    refine ⟨insert x Y,?_⟩
    convert step using 1 <;> first | rfl | ext; simp

theorem sound (sub : F ⊆ N.E) (h : shortest N F x y = some r) :
    ∃ Z, Path N.real F x y (r.cost:ℝ) 0 r.edges Z :=
  soundRows sub (look_mem h)


end WA.Exec
