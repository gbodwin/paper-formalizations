import OnlineReachabilityPreservers.HalfSixPieceReduction

/-! Realize freely chosen distant arc starts and immediate early returns.
The main row lists the integers below m+t. Each of its last t vertices
has a separate terminal and a separate intermediate vertex. One disjoint
padding path allows the mean length to be prescribed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
open Finset

structure Plan where
  m : ℕ
  t : ℕ
  w : ℕ
  a : Fin t → ℕ
  far : ∀ j, a j + 6 ≤ m+j.val

namespace Plan
variable (g : Plan)
abbrev N := g.m + g.t
abbrev n := g.N + 2*g.t + g.w
abbrev p := 4*g.t+2
abbrev V := Fin g.n
abbrev I := Fin g.p

def main : g.I := ⟨4*g.t,by unfold p;omega⟩
def pad : g.I := ⟨4*g.t+1,by unfold p;omega⟩
def left (j : Fin g.t) : g.I := ⟨j.val,by unfold p;omega⟩
def right (j : Fin g.t) : g.I := ⟨g.t+j.val,by unfold p;omega⟩
def out (j : Fin g.t) : g.I := ⟨2*g.t+j.val,by unfold p;omega⟩
def back (j : Fin g.t) : g.I := ⟨3*g.t+j.val,by unfold p;omega⟩

def low (j : Fin g.t) : g.V := ⟨g.a j,by have := g.far j; unfold n N;omega⟩
def high (j : Fin g.t) : g.V := ⟨g.m+j.val,by unfold n N;omega⟩
def prev (j : Fin g.t) : g.V := ⟨g.m+j.val-1,by unfold n N;omega⟩
def sink (j : Fin g.t) : g.V := ⟨g.N+j.val,by unfold n;omega⟩
def mid (j : Fin g.t) : g.V := ⟨g.N+g.t+j.val,by unfold n;omega⟩

def spine := List.ofFn (fun j : Fin g.N => (⟨j.val,by unfold n;omega⟩ : g.V))
def extra := List.ofFn (fun j : Fin g.w => (⟨g.N+2*g.t+j.val,by unfold n;omega⟩ : g.V))

def rows (i : g.I) : List g.V :=
  if h : i.val < g.t then
    let j : Fin g.t := ⟨i.val,h⟩
    [g.low j,g.sink j]
  else if h : i.val < 2*g.t then
    let j : Fin g.t := ⟨i.val-g.t,by omega⟩
    [g.high j,g.sink j]
  else if h : i.val < 3*g.t then
    let j : Fin g.t := ⟨i.val-2*g.t,by omega⟩
    [g.high j,g.mid j]
  else if h : i.val < 4*g.t then
    let j : Fin g.t := ⟨i.val-3*g.t,by omega⟩
    [g.mid j,g.prev j]
  else if i.val = 4*g.t then g.spine else g.extra

@[simp] theorem main_row : g.rows g.main = g.spine := by
  unfold rows main
  simp only
  split_ifs <;> first | rfl | omega

@[simp] theorem pad_row : g.rows g.pad = g.extra := by
  unfold rows pad
  simp only
  split_ifs <;> first | rfl | omega

@[simp] theorem left_row (j : Fin g.t) : g.rows (g.left j) = [g.low j,g.sink j] := by
  simp [rows,left,j.isLt]

@[simp] theorem right_row (j : Fin g.t) : g.rows (g.right j) = [g.high j,g.sink j] := by
  simp [rows,right,show g.t+j.val < 2*g.t by omega]

@[simp] theorem out_row (j : Fin g.t) : g.rows (g.out j) = [g.high j,g.mid j] := by
  simp [rows,out,show ¬ 2*g.t+j.val < g.t by omega,show 2*g.t+j.val < 3*g.t by omega]

@[simp] theorem back_row (j : Fin g.t) : g.rows (g.back j) = [g.mid j,g.prev j] := by
  simp [rows,back,show ¬ 3*g.t+j.val < g.t by omega,show ¬ 3*g.t+j.val < 2*g.t by omega,
    show 3*g.t+j.val < 4*g.t by omega]

theorem cases_row (i : g.I) : i = g.main ∨ i = g.pad ∨
    ∃ j, i = g.left j ∨ i = g.right j ∨ i = g.out j ∨ i = g.back j := by
  have hi : i.val < 4*g.t+2 := i.isLt
  by_cases a : i.val < g.t
  · exact .inr (.inr ⟨⟨i.val,a⟩,.inl rfl⟩)
  by_cases b : i.val < 2*g.t
  · exact .inr (.inr ⟨⟨i.val-g.t,by omega⟩,.inr (.inl (Fin.ext (show i.val = g.t+(i.val-g.t) by omega)))⟩)
  by_cases c : i.val < 3*g.t
  · exact .inr (.inr ⟨⟨i.val-2*g.t,by omega⟩,.inr (.inr (.inl (Fin.ext
      (show i.val = 2*g.t+(i.val-2*g.t) by omega))))⟩)
  by_cases d : i.val < 4*g.t
  · exact .inr (.inr ⟨⟨i.val-3*g.t,by omega⟩,.inr (.inr (.inr (Fin.ext
      (show i.val = 3*g.t+(i.val-3*g.t) by omega))))⟩)
  rcases show i.val = 4*g.t ∨ i.val = 4*g.t+1 by omega with h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))

theorem on_spine (x : g.V) : x ∈ g.rows g.main ↔ x.val < g.N := by
  rw [main_row,spine,List.mem_ofFn]
  exact ⟨fun ⟨j,e⟩ => e ▸ j.isLt,fun h => ⟨⟨x.val,h⟩,rfl⟩⟩

theorem rank {x : g.V} (hx : x ∈ g.rows g.main) : (g.rows g.main).idxOf x = x.val := by
  rw [main_row,spine] at hx ⊢
  have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  rw [List.getElem_ofFn] at e
  exact congrArg Fin.val e

theorem on_extra {x : g.V} (hx : x ∈ g.rows g.pad) : g.N+2*g.t ≤ x.val := by
  rw [pad_row,extra,List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩ := hx
  exact Nat.le_add_right ..

end Plan
end OnlineReachabilityPreservers.RankWindows
