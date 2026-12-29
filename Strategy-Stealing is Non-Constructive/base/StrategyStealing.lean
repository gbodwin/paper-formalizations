import Promise
import Width
import Examples
import Generate
import Machine
namespace Steal

/-- Neither player can force victory against a winning strategy. -/
theorem incompatible {X : Type} {R B : Goal X} {A C : Hand X} {t : Bool}
    (h : Force R B t A C) : ¬ Force B R (!t) C A := by
  induction h with
  | done a _ => exact fun g => g.clear a
  | @play A C i n f _ ih =>
    intro g
    cases g with
    | done b _ => exact n b
    | wait _ _ next => exact ih (next i f)
  | wait n _ _ ih =>
    intro g
    cases g with
    | done b _ => exact n b
    | play _ f cont => exact ih _ f cont

/-- First prefer a win, then a non-loss. -/
def Best {X : Type} (W : Goal X) (x : X) :=
  Optimal W x ∧ ∀ y, (¬ Force W W true nil (put nil y)) → ¬ Force W W true nil (put nil x)
theorem best_iff {X : Type} {W : Goal X} (h : ∃ y, Winning W y) (x : X) :
    Best W x ↔ Winning W x := by
  obtain ⟨y,w⟩ := h
  exact ⟨fun z => z.1 y w,fun z => ⟨fun _ _ => z,fun _ _ => incompatible z⟩⟩

namespace Code
open Hex Order
variable {n : Nat}
theorem mapNodup {X Y : Type} {xs : List X} (h : xs.Nodup) (f : X → Y)
    (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun a e => a (inj _ _ e))
theorem cellsNodup (n : Nat) : (cells n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun _ _ => mapNodup (List.nodup_finRange _) _ (by simp)
  · apply (List.nodup_finRange n).imp
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)
theorem blankNodup (Q : Hex.Board n) : (blanks Q).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply (cellsNodup n).imp
  intro a b ne x hx y hy eq
  split at hx <;> split at hy <;> simp_all
  grind
theorem inputNodup (Q : Hex.Board n) : (inputs Q).Nodup := by
  have a (k : Bool) := mapNodup (blankNodup Q) (Tile.cell k) (by simp)
  unfold inputs
  simp [List.nodup_append,a]
  grind
theorem bitInj {x y : Bool} (h : bit x = bit y) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction
theorem tileInj (Q : Hex.Board n) (x y : Tile (Blank Q)) :
    tileId x = tileId y → x = y := by
  cases x <;> cases y <;> simp [tileId]
  intro k h g
  exact ⟨bitInj k,Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext g))⟩
theorem regInj (x y : Reg n) : regId x = regId y → x = y := by
  rcases x with ⟨a,b,i,j⟩
  rcases y with ⟨c,d,p,q⟩
  simp [regId]
  intro u v h g
  exact ⟨bitInj u,bitInj v,Fin.ext h,Fin.ext g⟩

/-- Named finite universe. Legal wire names consist of a role tag or a
    coordinate triple prefixed by 2. Registers have four-word names. -/
structure Identical where
  I : Type
  J : Type
  xs : List I
  cover : Covers xs
  once : xs.Nodup
  u : I → List Nat
  v : J → List Nat
  iu : ∀ x y, u x = u y → x = y
  iv : ∀ x y, v x = v y → x = y
  wire : ∀ x, u x = [0] ∨ u x = [1] ∨ ∃ a b c, u x = [2,a,b,c]
  reg : ∀ x, (v x).length = 4
  C : Circuit I J
  drawFree : DrawFree C.wins C.wins
  start : ¬ C.wins nil

theorem Identical.live (q : Identical) : ∃ x, Winning q.C.wins x := by
  apply symmetricLive q.xs q.cover _ q.drawFree q.start
  rintro A B h ⟨Y,s,w⟩
  exact ⟨Y,fun i y => h i (s i y),w⟩

def SMMMove : Search where
  Query := Identical
  render q := encodePair q.u q.v q.xs q.C
  answers q y := ∃ i, q.u i = y ∧ Best q.C.wins i

structure SourceHex where
  dim : Nat
  pos : 0 < dim
  Q : Hex.Board dim

def smm (hex : HexTheorem) (s : SourceHex) : Identical where
  I := Tile (Blank s.Q)
  J := Reg s.dim
  xs := inputs s.Q
  cover := (theorem15 s.Q hex s.pos).1
  once := inputNodup _
  u := tileId
  v := regId
  iu := tileInj s.Q
  iv := regInj
  wire := by intro x; cases x <;> simp [tileId]
  reg := fun _ => rfl
  C := build s.Q
  drawFree := by
    intro A
    exact Classical.or_iff_not_imp_right.mpr
      (((theorem15 s.Q hex s.pos).2.2.2.1 A).mpr)
  start := by rw [implements]; simp [pair,nil]

def Reisch22 := DecisionHard (fun s : SourceHex => hexData s.Q) (fun s => decision s.Q)
theorem smm_hard (hex : HexTheorem) (reisch : Reisch22) : SearchHard SMMMove := by
  apply transfer SMMMove reisch hexProg (smm hex) (fun s => hexCorrect s.Q)
  · intro s
    have h := (smm hex s).live
    obtain ⟨x,w⟩ := h
    exact ⟨_,x,rfl,(best_iff (smm hex s).live x).mpr w⟩
  · rintro s _ ⟨i,rfl,h⟩
    change Tile (Blank s.Q) at i
    have m := (theorem15 s.Q hex s.pos).2.2.2.2.2 i h.1
    change (tileId i).headD 0 ≠ 0 ↔ decision s.Q
    rw [← m]
    cases i <;> simp [tileId]

structure SourceOrder where
  n : Nat
  P : Order (Fin n)
structure Minimum : Type 1 where
  n : Nat
  P : Order (Option (Fin n))
  least : ∃ m, ∀ y, P.le m y = true
def MPMove : Search where
  Query := Minimum
  render q := (q.n+1) :: matrix (elements q.n) q.P
  answers q y := ∃ i : Option (Fin q.n), [i.elim 0 (fun j => j.val + 1)] = y ∧ Move q.P i

def mp (s : SourceOrder) : Minimum := ⟨s.n,bottom s.P,none,fun _ => rfl⟩
def Grier27 := DecisionHard (fun s : SourceOrder => posetData s.P)
    (fun s => Result s.P full true)
theorem mp_hard (grier : Grier27) : SearchHard MPMove := by
  apply transfer MPMove grier posetProg mp (fun s => posetCorrect s.P)
  · intro s
    obtain ⟨i,w⟩ := (theorem18 _ List.mem_finRange s.P).2.1
    exact ⟨_,i,rfl,w⟩
  · rintro s _ ⟨i,rfl,h⟩
    have m := (theorem18 _ List.mem_finRange s.P).2.2 i h
    rw [← m]
    cases i <;> simp [mp,Option.elim]
end Code
end Steal
