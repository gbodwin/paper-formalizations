import AllEight.Scale
open Finset
namespace WA.Exec.Pair
variable {V : Type}

structure Trail (V : Type) where
  cost : ℚ
  count : ℕ
  edges : Ed V
  nodes : Finset V

def rank (r : Trail V) : ℚ := r.count

/-- First minimize cost, then minimize omissions among paths at that cost. -/
def best (ts : List (Trail V)) : Option (Trail V) :=
  match least Trail.cost ts with
  | none => none
  | some a => least rank (ts.filter fun b => b.cost == a.cost)

theorem best_mem {ts : List (Trail V)} {r : Trail V} (e : best ts = some r) : r ∈ ts := by
  unfold best at e
  split at e
  · contradiction
  exact (List.mem_filter.mp (least_mem e)).1

theorem best_le {ts : List (Trail V)} {t : Trail V} (ht : t ∈ ts) :
    ∃ r, best ts = some r ∧ (r.cost:ℝ) ≤ t.cost ∧ (t.cost = r.cost → r.count ≤ t.count) := by
  obtain ⟨b,hb,le⟩ := least_le Trail.cost ht
  let s := ts.filter fun a => a.cost == b.cost
  have h : b ∈ s := List.mem_filter.mpr ⟨least_mem hb,by simp⟩
  obtain ⟨r,hr,_⟩ := least_le rank h
  have eq : r.cost = b.cost := by simpa using (List.mem_filter.mp (least_mem hr)).2
  refine ⟨r,by rw [best,hb]; exact hr,by rw [eq]; exact Rat.cast_le.mpr le,?_⟩
  intro he
  have g : t ∈ s := List.mem_filter.mpr ⟨ht,by simp [he,eq]⟩
  obtain ⟨z,hz,le⟩ := least_le rank g
  rw [hr] at hz
  cases hz
  unfold rank at le
  exact_mod_cast le

abbrev Book (V : Type) := List (V × Trail V)
variable [LinearOrder V] [Fintype V] {N : Network V} {F A : Ed V}
  {x y z : V} {Z : Finset V} {a : ℝ} {i k : ℕ}

def start (x : V) : Trail V := ⟨0,0,∅,{x}⟩

def step (N : Network V) (F : Ed V) (x z : V) (r : Trail V) : Trail V :=
  ⟨N.w s(x,z) + r.cost,(if s(x,z) ∈ F then 0 else 1) + r.count,
    insert s(x,z) r.edges,insert x r.nodes⟩

def options (N : Network V) (F : Ed V) (y x : V) (T : Book V) : List (Trail V) :=
  (if x = y then [start x] else []) ++
    T.filterMap fun p => if s(x,p.1) ∈ N.E then some (step N F x p.1 p.2) else none

def book (N : Network V) (F : Ed V) (y : V) : ℕ → Book V
  | 0 => []
  | k+1 =>
    let T := book N F y k
    (vertices V).filterMap fun x =>
      (best (options N F y x T)).map (fun r => (x,r))

def route (N : Network V) (F : Ed V) (x y : V) : Option (Trail V) :=
  best ((book N F y (Fintype.card V)).filterMap fun p => if p.1 = x then some p.2 else none)

variable {r : Trail V} {T : Book V}

omit [Fintype V] in
theorem options_iff : r ∈ options N F y x T ↔
    (x = y ∧ r = start x) ∨ ∃ z p, (z,p) ∈ T ∧ s(x,z) ∈ N.E ∧ step N F x z p = r := by
  unfold options
  rw [List.mem_append]
  apply or_congr
  · split <;> simp_all
  rw [List.mem_filterMap]
  simp [Prod.exists,ite_eq_iff]

theorem book_iff : (x,r) ∈ book N F y (k+1) ↔
    best (options N F y x (book N F y k)) = some r := by
  rw [book,List.mem_filterMap]
  constructor
  · rintro ⟨z,_,eq⟩
    obtain ⟨p,h,e⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h
  intro e
  exact ⟨x,by simp [vertices],by simp [e]⟩

theorem book_sound (hr : (x,r) ∈ book N F y k) :
    Path N.real F x y (r.cost:ℝ) r.count r.edges r.nodes := by
  induction k generalizing x r with
  | zero => simp [book] at hr
  | succ k ih =>
    rcases options_iff.mp (best_mem (book_iff.mp hr)) with ⟨rfl,rfl⟩|⟨z,p,h,e,rfl⟩
    · simp only [start,Rat.cast_zero]; exact .nil _
    have q := Path.step (G := N.real) e (ih h)
    simp only [step,Rat.cast_add]
    convert q using 1 <;> first | rfl | ext; simp | unfold miss; split <;> simp_all

theorem route_sound (h : route N F x y = some r) :
    Path N.real F x y (r.cost:ℝ) r.count r.edges r.nodes := by
  obtain ⟨⟨z,p⟩,mem,e⟩ := List.mem_filterMap.mp (best_mem h)
  simp [ite_eq_iff] at e
  obtain ⟨rfl,rfl⟩ := e
  exact book_sound mem

end WA.Exec.Pair
