import HandoffLine
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V]

abbrev Place (V : Type*) := V → ℕ → V
def matrix (K : ℕ) (N : V → Finset V) (f : Place V) := fun u => load K (f u) (N u).card
def change (K : ℕ) (N : V → Finset V) (f : Place V) (u x : V) (Y : Finset V) :=
  let z := repair K (f u) (N u) Y x
  (Function.update f u z.1,z.2.map (Op.cell u))

theorem change_ok (G : Graph V) {K : ℕ} (pos : 0<K) {N : V → Finset V} {f : Place V}
    (h : ∀ u, Exact (f u) (N u)) {u x : V} {Y : Finset V}
    (m : ∀ v, v ≠ x → (v ∈ N u ↔ v ∈ Y)) :
    let z := change K N f u x Y
    let N' := Function.update N u Y
    let g : Scene V := ⟨G,matrix K N f⟩
    (∀ v, Exact (z.1 v) (N' v)) ∧ z.2.length ≤ 3 ∧ Trace K g z.2 ∧
      z.2.foldl act g = ⟨G,matrix K N' z.1⟩ := by
  intro z N' g
  obtain ⟨a,b,c,e⟩ := repair_ok pos (h u) m
  obtain ⟨s,t⟩ := line g u K _ c
  refine ⟨?_,by simpa [z,change] using b,s,t.trans ?_⟩
  · intro v
    by_cases eq : v=u
    · subst v;simpa [N',z,change] using a
    · simp [N',z,change,eq,h]
  · change Scene.mk G (Function.update (matrix K N f) u
      ((repair K (f u) (N u) Y x).2.foldl run (load K (f u) (N u).card))) = _
    rw [e]
    congr 1
    funext v
    by_cases eq : v=u <;> simp [matrix,z,N',change,eq]

structure Bank (V : Type*) where
  graph : Graph V
  pos : Place V

variable [Fintype V]
def Bank.ok (s : Bank V) := ∀ u, Exact (s.pos u) (nbr s.graph u)
def Bank.view (s : Bank V) (K : ℕ) : Scene V := ⟨s.graph,matrix K (nbr s.graph) s.pos⟩
def Bank.book (s : Bank V) (K : ℕ) := layout K s.graph s.pos

def empty : Bank V := ⟨∅,fun u _ => u⟩
theorem init : (empty (V:=V)).ok := by simp [Bank.ok,empty,Exact,nbr]

def edit (K : ℕ) (s : Bank V) (e : V × V) : Bank V × List (Op V) :=
  let G := flip s.graph e
  let a := change K (nbr s.graph) s.pos e.1 e.2 (nbr G e.1)
  let b := change K (Function.update (nbr s.graph) e.1 (nbr G e.1)) a.1 e.2 e.1 (nbr G e.2)
  (⟨G,b.1⟩,.arc e :: (a.2 ++ b.2))

theorem stable (G : Graph V) (u v a b : V) (h : ¬(u=a ∧ v=b)) (k : ¬(u=b ∧ v=a)) :
    b ∈ nbr G a ↔ b ∈ nbr (flip G (u,v)) a := by
  simp only [mem_nbr,Adj,flip_mem,Prod.mk.injEq]
  grind

theorem edit_ok {K : ℕ} (pos : 0<K) {s : Bank V} (h : s.ok) (e : V × V) :
    let z := edit K s e
    z.1.graph = flip s.graph e ∧ z.1.ok ∧ z.2.length ≤ 7 ∧
    Trace K (s.view K) z.2 ∧ z.2.foldl act (s.view K) = z.1.view K := by
  obtain ⟨u,v⟩ := e
  let G := flip s.graph (u,v)
  let a := change K (nbr s.graph) s.pos u v (nbr G u)
  let N := Function.update (nbr s.graph) u (nbr G u)
  let b := change K N a.1 v u (nbr G v)
  obtain ⟨ha,la,sa,ea⟩ := change_ok G pos h
    (u:=u) (x:=v) (Y:=nbr G u) (fun w n => stable _ u v _ _ (by grind) (by grind))
  have same (w : V) (n : w ≠ u) : w ∈ N v ↔ w ∈ nbr G v := by
    by_cases eq : v=u
    · subst v; simp [N]
    rw [show N v = nbr s.graph v from Function.update_of_ne eq ..]
    exact stable _ u v _ _ (by grind) (by grind)
  obtain ⟨hb,lb,sb,eb⟩ := change_ok G pos ha same
  have eq : Function.update N v (nbr G v) = nbr G := by
    funext w
    by_cases x : w=v
    · subst w;simp
    by_cases y : w=u
    · subst w;simp [N,x]
    rw [Function.update_of_ne x,show N w = nbr s.graph w from Function.update_of_ne y ..]
    ext t
    exact stable _ u v _ _ (by grind) (by grind)
  change (∀ w, Exact (b.1 w) ((Function.update N v (nbr G v)) w)) at hb
  rw [eq] at hb
  change b.2.foldl act ⟨G,matrix K N a.1⟩ = ⟨G,matrix K (Function.update N v (nbr G v)) b.1⟩ at eb
  rw [eq] at eb
  change a.2.length ≤ 3 at la
  change b.2.length ≤ 3 at lb
  refine ⟨rfl,hb,?_,?_,?_⟩
  · change (Op.arc (u,v)::(a.2++b.2)).length ≤ 7
    rw [List.length_cons,List.length_append]; omega
  · refine ⟨trivial,?_⟩
    change Trace K ⟨G,matrix K (nbr s.graph) s.pos⟩ (a.2++b.2)
    rw [trace_cat]
    exact ⟨sa,ea.symm ▸ sb⟩
  · change (a.2++b.2).foldl act ⟨G,matrix K (nbr s.graph) s.pos⟩ = ⟨G,matrix K (nbr G) b.1⟩
    rw [List.foldl_append]; exact (congrArg (b.2.foldl act) ea).trans eb

end DynamicSpanners.Regroup.Link
