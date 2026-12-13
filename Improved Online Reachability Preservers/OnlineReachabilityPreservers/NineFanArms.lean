import OnlineReachabilityPreservers.TerminalNineMaximum

/-! Three local tests after excluding a small arbitrary set of other paths.
A four-step cycle is tested only at the departure on its latest path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

def Avoid (B : Finset (Fin p)) (a : List (Fin p)) := ∀ j ∈ a, j ∉ B

def Loop (rows : Family n p) (i : Fin p) (v : Fin n) (R : Fin p)
    (l : ℕ) (b : List (Fin p)) :=
  ∃ y, Before rows i v y ∧ Guarded rows (fun j z => z = v → j < R) y v b ∧
    (i :: b).Nodup ∧ b.length + 1 = l

inductive Need where
  | small | early | pair
  deriving DecidableEq

instance : Fintype Need where
  elems := {.small, .early, .pair}
  complete := by intro m; cases m <;> simp

def Has (rows : Family n p) (i : Fin p) (v : Fin n) (B : Finset (Fin p)) : Need → Prop
  | .small => ∃ R a, Entrance rows 1 v i R a ∧ Avoid B (R :: a)
  | .early => ∃ b, Loop rows i v i 4 b ∧ Avoid B b
  | .pair => ∃ R S a b, R < S ∧ Entrance rows 3 v i S a ∧ Loop rows i v R 6 b ∧
      Avoid B (S :: a) ∧ Avoid B b

variable {B : Finset (Fin p)}

theorem raise_front (ss : ∀ j, (rows j).Nodup) (sub : ∀ j, (part j).Sublist (rows j))
    (off : ∀ j z, z ∈ part j → j ∉ B) (e : Entrance part t v i R a) :
    Entrance rows t v i R a ∧ Avoid B (R :: a) := by
  obtain ⟨len,nd,x,u,river,walk,step⟩ := e
  have lift {c x y} (s : Before part c x y) := listBefore_of_sublist (ss c) (sub c) s
  refine ⟨⟨len,nd,x,u,lift river,walk.mono (fun _ _ _ s => lift s)
    (fun _ _ h => h),lift step⟩,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|m
  · exact off _ _ river.1
  obtain ⟨z,on⟩ := walk.route.active m
  exact off _ z on

theorem raise_back (ss : ∀ j, (rows j).Nodup) (sub : ∀ j, (part j).Sublist (rows j))
    (off : ∀ j z, z ∈ part j → j ∉ B) (e : Loop part i v R t b) :
    Loop rows i v R t b ∧ Avoid B b := by
  obtain ⟨y,step,tail,nd,len⟩ := e
  have lift {c x y} (s : Before part c x y) := listBefore_of_sublist (ss c) (sub c) s
  refine ⟨⟨y,lift step,tail.mono (fun _ _ _ s => lift s) (fun _ _ h => h),nd,len⟩,?_⟩
  intro j hj
  obtain ⟨z,on⟩ := tail.route.active hj
  exact off _ z on

theorem lift_has {m : Need} (ss : ∀ j, (rows j).Nodup) (sub : ∀ j, (part j).Sublist (rows j))
    (off : ∀ j z, z ∈ part j → j ∉ B) (e : Has part i v ∅ m) : Has rows i v B m := by
  cases m with
  | small =>
    obtain ⟨R,a,h,_⟩ := e
    exact ⟨R,a,raise_front ss sub off h⟩
  | early =>
    obtain ⟨a,h,_⟩ := e
    exact ⟨a,raise_back ss sub off h⟩
  | pair =>
    obtain ⟨R,S,a,b,lt,h,k,_⟩ := e
    obtain ⟨front,p1⟩ := raise_front ss sub off h
    obtain ⟨back,p2⟩ := raise_back ss sub off k
    exact ⟨R,S,a,b,lt,front,back,p1,p2⟩

theorem all_below (r : Route rows x v a) (lt : ∀ j ∈ a, j < i) :
    Guarded rows (fun j z => z = v → j < i) x v a := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ⟨step,fun _ => lt _ (by simp)⟩ (ih fun j m => lt j (by simp [m]))

theorem empty_avoid : Avoid (∅ : Finset (Fin p)) a := fun _ _ => notMem_empty _

theorem sparse_of_avoid (m : Need) (absent : ∀ ⦃i v⦄, v ∈ rows i → ¬ Has rows i v ∅ m) :
    Sparse rows 1 := by
  cases m with
  | small =>
    refine sparse_of_missing (fun i v on => ⟨.short,?_⟩)
    rintro ⟨R,a,h⟩
    exact absent on ⟨R,a,h,empty_avoid⟩
  | early =>
    refine sparse_of_missing (fun _ _ _ => ⟨.four,?_⟩)
    rintro ⟨R,y,b,step,back,nd,len⟩
    obtain ⟨j,u,z,a,cmp,rest,size,one,away,earlier⟩ :=
      latest (.cons step back.route) nd (by simp)
    rw [List.length_cons] at size
    exact absent cmp.1 ⟨a,⟨z,cmp,all_below rest earlier,
      List.nodup_cons.mpr ⟨away,one⟩,by omega⟩,empty_avoid⟩
  | pair =>
    refine sparse_of_missing (fun i v on => ⟨.six,?_⟩)
    rintro ⟨R,⟨y,b,s,r,d,l⟩,S,lt,a,h⟩
    exact absent on ⟨R,S,a,b,lt,h,⟨y,s,r,d,l⟩,empty_avoid,empty_avoid⟩

end OnlineReachabilityPreservers.NineFan
