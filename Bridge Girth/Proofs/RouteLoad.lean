import LPFlow
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}

def copies {Y : Type} (l : List X) (key : X → Y) (w : X → Nat) :=
  l.flatMap (fun i => List.replicate (w i) (key i))

theorem size {Y : Type} (key : X → Y) (w : X → Nat) : (copies l key w).length=total l w := by
  simp [copies,List.length_flatMap,total]

theorem usage {Y : Type} (key : X → Y) (w : X → Nat) (D : Y → Prop) :
    count (copies l key w) D=total (select l (fun i => D (key i))) w := by
  induction l with
  | nil => simp [copies,count,select]
  | cons i l ih =>
    have p : count (List.replicate (w i) (key i)) D =
        if D (key i) then w i else 0 := by
      generalize w i=n
      induction n with
      | zero => simp [count,select]
      | succ n a =>
        by_cases h : D (key i) <;>
          simp [count,select,List.replicate_succ,h] at *
    have app : ∀ l m : List Y, count (l++m) D = count l D + count m D := by
      intros;simp [count,select]
    change count (List.replicate (w i) (key i) ++ copies l key w) D=_
    rw [app,p,ih]
    by_cases h : D (key i) <;> simp [select,h]

noncomputable def edgeSets (l : List X) (key : X → P × List (Link P V W)) :=
  (l.flatMap (fun i => (key i).2)).map (fun e => select l (fun i => e∈(key i).2))

noncomputable def channels (l : List X) (key : X → P × List (Link P V W)) (rs : List P) :=
  rs.map (fun r => select l (fun i => (key i).1=r))

def Routes (G : Node P V W → Node P V W → Prop) (ds : List P)
    (l : List X) (key : X → P × List (Link P V W)) :=
  ∀ i∈l, (key i).1∈ds ∧ RouteList G (.src (key i).1) (.dst (key i).1) (key i).2 ∧ (key i).2.Nodup

theorem sends {b : Nat} {w : X → Nat} (r : Routes G ds l key) (p : 0<b)
    (load : ∀ j∈edgeSets l key, total j w≤b) : Sends G ds (copies l key w) b := by
  refine ⟨p,?_,?_⟩
  · intro i h
    obtain ⟨a,m,t⟩ := List.mem_flatMap.mp h
    exact (List.mem_replicate.mp t).2.symm ▸ r a m
  intro e
  rw [usage]
  by_cases h : ∃ i∈l, e∈(key i).2
  · exact load _ (List.mem_map.mpr ⟨e,List.mem_flatMap.mpr h,rfl⟩)
  have eq : select l (fun i => e∈(key i).2) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun i m => h ⟨i,sel.mp m⟩
  rw [eq,Dye.empty]
  omega
end Bridge.Clean.LP
