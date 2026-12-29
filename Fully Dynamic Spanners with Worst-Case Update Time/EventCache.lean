import EventIndex
namespace DynamicSpanners.Events
open Finset Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

def Vault (V : Type*) : Plan → Type _
  | .base _ => Index V
  | .layer _ _ _ r => List (Index V) × Vault V r

def mirror (S : ℕ → Finset V) : (p : Plan) → State V p → Vault V p
  | .base d,g => index d (S d) g
  | .layer _ _ d r,(gs,q) => (gs.map (index d (S d)),mirror S r q)

def scatter (s d : ℕ) (S : Finset V) (b : Bool) (e : Edge V) :
    List (Graph V) → List (Index V) → List (Index V)
  | g::gs,a::as => if focus s b e g then patchAt d S g b e a :: as
                  else a :: scatter s d S b e gs as
  | _,_ => []

theorem scatter_ok (s d : ℕ) (S : Finset V) (b : Bool) (e : Edge V) (gs : List (Graph V)) :
    scatter s d S b e gs (gs.map (index d S)) =
      (target s b e gs).map (index d S) := by
  induction gs with
  | nil => simp [target_zero,scatter]
  | cons g gs ih =>
    rw [target_step,List.map_cons,scatter]
    split <;> simp [patch_ok,ih]

structure Book (V : Type*) (p : Plan) where
  main : State V p
  idx : Vault V p

def alone (S : ℕ → Finset V) (p : Plan) (q : State V p) : Book V p :=
  ⟨q,mirror S p q⟩

def send (S : ℕ → Finset V) : (p : Plan) → Book V p → Bool → Edge V → Result (Book V p)
  | .base d,⟨g,a⟩,b,e =>
    ⟨⟨edit b e g,patchAt d (S d) g b e a⟩,1,service d b e g⟩
  | .layer s _ d r,⟨(gs,q),(as,i)⟩,b,e =>
    let z := route s d b e gs
    let table := scatter s d (S d) b e gs as
    let y := many (send S r) ⟨q,i⟩ (script z.minus z.plus)
    ⟨⟨(z.tables,y.state.main),(table,y.state.idx)⟩,1+y.calls,z.work+y.work⟩

def mapResult {α β : Type*} (f : α → β) (z : Result α) : Result β :=
  ⟨f z.state,z.calls,z.work⟩

omit [LinearOrder V] [Fintype V] in
theorem many_map {α β : Type*} {f : α → β}
    {x : α → Bool → Edge V → Result α} {y : β → Bool → Edge V → Result β}
    (corr : ∀ a b e, y (f a) b e = mapResult f (x a b e))
    (a : α) (xs : List (Bool × Edge V)) :
    many y (f a) xs = mapResult f (many x a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨b,e⟩ := u
    simp only [many,corr,mapResult,ih]

theorem send_ok (S : ℕ → Finset V) (p : Plan) (q : State V p) (b : Bool) (e : Edge V) :
    send S p (alone S p q) b e = mapResult (alone S p) (drive p q b e) := by
  induction p generalizing b e with
  | base d =>
    change Graph V at q
    simp only [alone,send,mirror,mapResult,drive]
    rw [patch_ok d (S d) q b e]
  | layer s t d r ih =>
    obtain ⟨gs,a⟩ := q
    have aux (xs : List (Bool × Edge V)) :
        many (send S r) ⟨a,mirror S r a⟩ xs =
        mapResult (alone S r) (many (drive r) a xs) := many_map ih a xs
    simp only [alone,send,mirror,scatter_ok,aux,mapResult,drive,(route_ok _ _ _ _ _).1]

def live (S : ℕ → Finset V) (p : Plan) (E : ℕ → Edge V) : ℕ → Book V p
  | 0 => alone S p p.start
  | i+1 =>
    let a := live S p E i
    (send S p a (absent p a.main (E i)) (E i)).state

theorem live_ok (S : ℕ → Finset V) (p : Plan) (E : ℕ → Edge V) (i : ℕ) :
    live S p E i = alone S p (run p E i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [live,ih,send_ok]; rfl

def read (S : ℕ → Finset V) : (p : Plan) → Vault V p → Graph V
  | .base d,a => view a (S d) ∪ Index.residual a
  | .layer _ _ d r,(as,i) => combine (as.map fun a => view a (S d)) ∪ read S r i

theorem read_ok (S : ℕ → Finset V) (p : Plan) (q : State V p) :
    read S p (mirror S p q) = p.output .three .three S q := by
  induction p with
  | base d =>
    change Graph V at q
    change view (index d (S d) q) (S d) ∪ B d q = _
    rw [view_ok]
    rfl
  | layer s t d r ih =>
    obtain ⟨gs,q⟩ := q
    simp only [mirror,read,ih,List.map_map,Function.comp_def,view_ok,output,emitAll,Mode.emit]

end DynamicSpanners.Events
