import Hierarchy.Rising
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper
noncomputable section
variable {V : Type} {G : Graph V} {γ : ℕ} {c : Paint V γ} {B : Finset (Row V γ)}

def hue (c : Paint V γ) (x : V) := (c x).val
def ask (p : Row V γ) (b : Bool) := if b then lastV p else atV p 0

structure Coherent (G : Graph V) (c : Paint V γ) (B : Finset (Row V γ)) : Prop where
  girth : Girth G γ
  hg : 0 < γ
  non : B.Nonempty
  inj : Set.InjOn (firstEdge (V := V) (γ := γ)) ↑B
  good : ∀ p ∈ B, Good G p ∧ ∀ i, c (p i) = i

namespace Coherent
variable (T : Coherent G c B)
include T

theorem value (p : B) (i : ℕ) (hi : i ≤ γ) : hue c (atV p.val i) = i := by
  simp only [hue,atV,(T.good _ p.property).2,min_eq_left hi]

theorem ends (p : B) (b : Bool) : hue c (ask p.val b) = if b then γ else 0 := by
  cases b
  · exact T.value p 0 (by omega)
  · exact T.value p γ le_rfl

def port (b : Bool) (x : V) :=
  if hue c x = (if b then γ else 0) then x else ask T.non.choose b

theorem port_level (b : Bool) (x : V) : hue c (T.port b x) = if b then γ else 0 := by
  unfold port
  by_cases e : hue c x = (if b then γ else 0)
  · rw [ite_eq_left e,e]
  rw [ite_eq_right e]
  exact T.ends ⟨_,T.non.choose_spec⟩ b

theorem port_hit (p : B) (b : Bool) : T.port b (ask p.val b) = ask p.val b := by
  simp [port,T.ends p b]

theorem step (p : B) (i : ℕ) (hi : i < γ) :
    up G (hue c) (atV p.val i) (atV p.val (i+1)) :=
  ⟨(T.good _ p.property).1.2 i hi, by rw [T.value p _ hi,T.value p _ hi.le]⟩

def base : Block V B V γ 1 where
  port := T.port
  ask p := ask p.val
  edge := up G (hue c)
  mark p x y := firstEdge p.val = (x,y)
  level := hue c
  bonus p x := if reachable G (hue c) (firstEdge p.val) x then 0 else 1
  bounded x := Nat.le_of_lt_succ (c x).isLt
  ends := T.port_level
  rises _ _ e := e.2
  exclusive p q _ _ e g := Subtype.ext (T.inj p.property q.property (e.trans g.symm))
  route p := by
    rw [T.port_hit,T.port_hit]
    apply walk_line (atV p.val)
    intro i hi
    refine ⟨T.step p i hi,?_⟩
    intro q m
    have eq : firstEdge q.val = (atV p.val i,atV p.val (i+1)) := m
    have h : atV q.val 0 = atV p.val i := congrArg Prod.fst eq
    have a := T.value q 0 (by omega)
    rw [h,T.value p i hi.le] at a
    subst i
    exact Subtype.ext (T.inj q.property p.property eq)
  cap _ _ := by split <;> omega
  atEnds p b := by
    rw [T.port_hit]
    cases b
    · have e : reachable G (hue c) (firstEdge p.val) (ask p.val false) := ⟨0,.nil _⟩
      simp [e]
    · have e : ¬reachable G (hue c) (firstEdge p.val) (ask p.val true) :=
        blocked T.girth T.hg (T.step p)
      simp [e]
  drop p x y e g := by
    have f : reachable G (hue c) (firstEdge p.val) x → reachable G (hue c) (firstEdge p.val) y := by
      rintro ⟨n,w⟩
      exact ⟨_,w.join (.step ⟨e,Ne.symm g⟩)⟩
    split <;> split <;> first | omega | contradiction | exact (by tauto)

theorem high : Girth (T.base.masked (fun _ => True)) γ := by
  apply subGirth T.girth
  rintro a b (e|e)
  · exact e.1.1
  · exact G.symm e.1.1

end Coherent
end
end Hierarchy.High
