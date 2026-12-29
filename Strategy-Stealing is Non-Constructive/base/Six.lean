import Completeness
namespace Steal.Six
open Steal.Compute DFS
abbrev V := Fin 6
def p (x : V) : V := if x = 1 then 3 else if x = 3 then 2 else if x = 2 then 1 else x

theorem cycle : ∀ x, p (p (p x)) = x := by decide
theorem bijective : (∀ x y, p x = p y → x = y) ∧ (∀ y, ∃ x, p x = y) :=
  ⟨fun x y h => by rw [← cycle x,← cycle y,h], fun y => ⟨p (p y),cycle y⟩⟩
def E : List (List V) :=
  [[0,1],[2,3],[2,4,5],[1,2,4],[1,2,5],[1,4,5],[0,3,5],[0,3,4]]
def F := E.map (List.map p)
theorem secondList : F = [[0,3],[1,2],[1,4,5],[3,1,4],[3,1,5],[3,4,5],[0,2,5],[0,2,4]] :=
  by decide

abbrev Form := Expr V Unit
def line : List V → Form
| [] => .lit true
| i::xs => .both (.inp i) (line xs)
def mk (L : List (List V)) : Circuit V Unit := ⟨[],Expr.anyOf L line⟩
def A := mk E
def B := mk F
def covers (L : List (List V)) : Goal V := fun S => ∃ e ∈ L, ∀ i ∈ e, S i
theorem accepts (L : List (List V)) (S : Hand V) :
    (mk L).accept S ↔ covers L S := by
  have h (e : List V) : (line e).eval S nil ↔ ∀ i ∈ e, S i := by
    induction e with
    | nil => simp [line,Expr.eval]
    | cons i e ih => simp [line,Expr.eval,ih]
  unfold Circuit.accept mk
  simp only [List.foldl_nil,Expr.anyEval,h,covers]

theorem reaches (L : List (List V)) : (mk L).wins = covers L := by
  funext S
  apply propext
  constructor
  · rintro ⟨Y,s,a⟩
    obtain ⟨e,m,g⟩ := (accepts L Y).mp a
    exact ⟨e,m,fun x h => s x (g x h)⟩
  · exact fun a => ⟨_,fun _ i => i,(accepts L S).mpr a⟩

def image (S : Hand V) : Hand V := fun x => S (p (p x))
theorem isomorphic (S : Hand V) : A.accept S ↔ B.accept (image S) := by
  rw [A,B,accepts,accepts]
  constructor
  · rintro ⟨e,m,h⟩
    refine ⟨e.map p,List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
    intro x mx
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp mx
    unfold image
    rw [cycle]; exact h _ k
  · rintro ⟨e,m,h⟩
    obtain ⟨g,z,rfl⟩ := List.mem_map.mp m
    refine ⟨g,z,?_⟩
    intro i mi
    have a := h (p i) (List.mem_map.mpr ⟨i,mi,rfl⟩)
    unfold image at a; rwa [cycle] at a

theorem drawFree : DrawFree A.wins B.wins := by
  intro S
  rw [A,B,reaches,reaches,secondList]
  simp [covers,E]
  grind

def init : Position V := ⟨[],[],List.finRange 6,false⟩
theorem proper : correct init := by
  exact ⟨List.nodup_finRange _,fun i => by simp [init,Free,Order.present]⟩
theorem computed : (solve (mm B A) 6 init).1 = true := by decide +kernel

theorem secondWins : Force B.wins A.wins false nil nil := by
  have h := (mm_correct B A 6 init proper (by decide)).mp computed
  have e : Order.present ([] : List V) = nil := by funext i; simp [Order.present,nil]
  simpa [forced,init,e] using h
end Steal.Six
