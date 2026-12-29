import VFTEmulators.Separator
import VFTEmulators.FaultSearch

namespace VFTEmulators.Finder
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {G H : Graph V} {F S : Finset V}
    {x y : V} {u t : ℕ}

abbrev Entry (V : Type) := ℕ × V × Finset V
abbrev Table (V : Type) := List (Entry V)

def Valid (G H : Graph V) (F : Finset V) (y : V) (a : Entry V) :=
  ∃ j ≤ a.1, Trace (leg G H) a.2.1 y j a.2.2 ∧ Disjoint a.2.2 F

def Covers (G H : Graph V) (F : Finset V) (y : V) (u : ℕ) (T : Table V) :=
  ∀ x j S, j ≤ u → Trace (leg G H) x y j S → Disjoint S F →
    ∃ R, (j,x,R) ∈ T

variable [Fintype V]
local notation "N" => Fintype.card V

/-- A prior row of cost j leaves u-j hops available for a first
emulator edge. Use the ordinary hop DP for this one leg. -/
def attach (G H : Graph V) (F : Finset V) (u : ℕ) (x : V) (a : Entry V) :=
  if x ≠ a.2.1 ∧ s(x,a.2.1) ∈ H then
    (Dual.findPath G F x a.2.1 (u-a.1)).map fun R => R ∪ a.2.2
  else none

def entry (G H : Graph V) (F : Finset V) (u : ℕ) (T : Table V) (x : V) :=
  ((T.filterMap (attach G H F u x)).head?).map fun S => (u,x,S)

def layers (G H : Graph V) (F : Finset V) (y : V) : ℕ → Table V
  | 0 => if y ∈ F then [] else [(0,y,{y})]
  | t+1 =>
    let T := layers G H F y t
    T ++ univ.toList.filterMap (entry G H F (t+1) T)

theorem length (G H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    (layers G H F y t).length ≤ (t+1)*N := by
  have h : 0 < N := Fintype.card_pos_iff.mpr ⟨y⟩
  induction t with
  | zero => simp only [layers]; split <;> simp; omega
  | succ t ih =>
    rw [layers,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih ((List.length_filterMap_le ..).trans (by simp))

theorem sound (G H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    ∀ a ∈ layers G H F y t, a.1 ≤ t ∧ Valid G H F y a := by
  induction t with
  | zero =>
    intro a ha
    rw [layers] at ha
    split at ha
    · simp at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨le_rfl,0,le_rfl,.nil _,by simp_all⟩
  | succ t ih =>
    intro a ha
    rw [layers,List.mem_append] at ha
    rcases ha with old | new
    · exact ⟨Nat.le_succ_of_le (ih a old).1,(ih a old).2⟩
    obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp new
    obtain ⟨R,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨p,hp,ad⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hit)
    obtain ⟨bound,j,jb,tail,ok⟩ := ih p hp
    unfold attach at ad
    split at ad
    · rename_i edge
      obtain ⟨U,legEq,rfl⟩ := Option.map_eq_some_iff.mp ad
      obtain ⟨i,ib,path,free⟩ := Dual.found legEq
      exact ⟨le_rfl,i+j,by change i+j ≤ t+1;omega,
        .cons ⟨edge,path⟩ tail,disjoint_union_left.mpr ⟨free,ok⟩⟩
    contradiction

theorem covers (G H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    Covers G H F y t (layers G H F y t) := by
  induction t with
  | zero =>
    intro x j S le p fr
    cases p with
    | nil => exact ⟨{y},by simp [layers,show y ∉ F by simpa using fr]⟩
    | @cons x z y m j U T e tail =>
      have h := e.2
      have ne := e.1.1
      cases h <;> simp_all [hop]
  | succ t ih =>
    intro x j S le p fr
    rw [layers]
    by_cases small : j ≤ t
    · obtain ⟨R,m⟩ := ih x j S small p fr
      exact ⟨R,List.mem_append_left _ m⟩
    have eq : j = t+1 := by omega
    cases p with
    | nil => omega
    | @cons x z y m j U T e tail =>
      obtain ⟨free,ok⟩ := disjoint_union_left.mp fr
      have pos : 0 < m := by
        have h := e.2
        have ne := e.1.1
        cases h with
        | nil => contradiction
        | cons r _ => rw [r.2.1];omega
      obtain ⟨R,mem⟩ := ih z j T (by omega) tail ok
      obtain ⟨A,hA⟩ := Dual.find_complete (show Dual.Reach G F x z (t+1-j) U from
        ⟨m,by omega,e.2,free⟩)
      let L := layers G H F y t
      have hit : A ∪ R ∈ L.filterMap (attach G H F (t+1) x) := by
        refine List.mem_filterMap.mpr ⟨(j,z,R),mem,?_⟩
        simp [attach, show x ≠ z from e.1.1,show s(x,z) ∈ H from e.1.2,hA]
      cases h : (L.filterMap (attach G H F (t+1) x)).head? with
      | none => rw [List.head?_eq_none_iff.mp h] at hit;contradiction
      | some Z =>
        refine ⟨Z,List.mem_append_right _ (List.mem_filterMap.mpr ⟨x,by simp,?_⟩)⟩
        change entry G H F (t+1) L x = _
        simp [entry,h,eq]
end
end VFTEmulators.Finder
