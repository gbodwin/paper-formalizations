import Directed.TieGuarantee
namespace Directed.Difference
open Finset
abbrev Arcs (V : Type) := List (V × V)
variable {V : Type} [LinearOrder V] [Fintype V] {c : V → V → ℚ} {d : V → ℚ}
    {D : Arcs V} {a b : V}

def score (l : Arcs V) (x : V → ℚ) := (l.map fun e => x e.2 - x e.1).sum
def Fits (c : V → V → ℚ) (d : V → ℚ) := ∀ i j, d j ≤ d i + c i j
def Tight (c : V → V → ℚ) (d : V → ℚ) (D : Arcs V) :=
  ∀ i j, (i,j) ∈ D → d j = d i + c i j
def link (c : V → V → ℚ) (d : V → ℚ) (D : Arcs V) (i j : V) :=
  d j = d i + c i j ∨ (j,i) ∈ D
instance (C : V → V → ℚ) (x : V → ℚ) (e : Arcs V) : DecidableRel (link C x e) := by
  unfold link; infer_instance

omit [LinearOrder V] [Fintype V] in
theorem bound (h : Tight c d D) {x} (u : Fits c x) : score D x ≤ score D d := by
  induction D with
  | nil => exact le_rfl
  | cons e t ih =>
    have p := h e.1 e.2 (List.mem_cons_self ..)
    have q := ih (fun i j m => h i j (List.mem_cons_of_mem _ m))
    simp only [score,List.map_cons,List.sum_cons] at q ⊢
    exact add_le_add (by linarith [u e.1 e.2]) q

def move (c : V → V → ℚ) (d : V → ℚ) (D : Arcs V) (a b : V) :=
  if d b = d a + c a b then (a,b)::D else D.erase (b,a)

omit [Fintype V] in
theorem erased (x : V → ℚ) (m : (b,a) ∈ D) :
    score (D.erase (b,a)) x = score D x + (x b - x a) := by
  induction D with
  | nil => simp at m
  | cons e t ih =>
    rcases List.mem_cons.mp m with eq|k
    · subst e; simp [score]; ring
    by_cases q : e = (b,a)
    · subst e; simp [score]; ring
    rw [List.erase_cons_tail (by simpa using q)]
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih k]; ring

omit [Fintype V] in
theorem moved (h : Tight c d D) (e : link c d D a b) :
    Tight c d (move c d D a b) ∧
    (∀ x, score (move c d D a b) x = score D x + (x b-x a)) ∧
    (move c d D a b).length ≤ D.length+1 ∧
    ∀ i j, i ≠ a → link c d D i j → link c d (move c d D a b) i j := by
  unfold move
  split
  next eq =>
    refine ⟨?_,fun _ => by simp [score,add_comm],by simp,?_⟩
    · intro i j m
      rcases List.mem_cons.mp m with p|p
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        exact eq
      exact h i j p
    intro i j _ p
    exact p.imp_right (List.mem_cons_of_mem _)
  next no =>
    have k := e.resolve_left no
    refine ⟨fun i j m => h i j (List.mem_of_mem_erase m),fun x => erased x k,
      (List.length_erase_le ..).trans (Nat.le_succ _),?_⟩
    intro i j ne p
    exact p.imp_right fun m => (List.mem_erase_of_ne (by simp [ne] : (j,i) ≠ (b,a))).mpr m

def walk (c : V → V → ℚ) (d : V → ℚ) (b : V) : V → List V → Arcs V → Arcs V
  | a,[],D => if a=b then D else move c d D a b
  | a,v::l,D => walk c d b v l (move c d D a v)

omit [LinearOrder V] [Fintype V] in
theorem change_link {G H : V → V → Prop} {l : List V} (p : Trace G a b l)
    (h : ∀ i ∈ a::l, ∀ j, G i j → H i j) : Trace H a b l := by
  induction p with
  | stay => exact .stay _
  | edge e => exact .edge (h _ List.mem_cons_self _ e)
  | step e _ ih => exact .step (h _ List.mem_cons_self _ e) (ih fun i m => h i (List.mem_cons_of_mem _ m))

omit [Fintype V] in
theorem walked {l : List V} (h : Tight c d D) (p : Trace (link c d D) a b l)
    (nr : (a::l).Nodup) :
    let E := walk c d b a l D
    Tight c d E ∧ (∀ x, score E x = score D x + (x b-x a)) ∧ E.length ≤ D.length + l.length + 1 := by
  induction l generalizing a D with
  | nil =>
    simp only [walk,List.length_nil,Nat.add_zero]
    split
    next he => subst b; exact ⟨h,by simp,by omega⟩
    next he =>
      cases p with
      | stay => contradiction
      | edge e =>
        obtain ⟨s,t,u,_⟩ := moved h e
        exact ⟨s,t,u⟩
  | cons v l ih =>
    cases p with
    | step e q =>
      obtain ⟨s,t,u,z⟩ := moved h e
      obtain ⟨na,nd⟩ := List.nodup_cons.mp nr
      have pr := change_link q (H:=link c d (move c d D a v))
        (fun i m j => z i j (by rintro rfl; contradiction))
      obtain ⟨w,y,f⟩ := ih s pr nd
      refine ⟨w,fun x => ?_,?_⟩
      · simp only [walk,y,t]; ring
      simp only [walk,List.length_cons]; omega
end Directed.Difference
