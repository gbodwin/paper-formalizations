import OnlineReachabilityPreservers.RavelInput
import OnlineReachabilityPreservers.RegularBridgeFreePaths
import OnlineReachabilityPreservers.FullDisjointUnion

/-! An input obstruction for the sufficient two-return count.
One long path has many sources and a shared first landing. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
open Finset
local notation "Before" => SourceAudit.BeforeIn

abbrev V (m : ℕ) := Fin (2*m+4) ⊕ (Fin m × Fin 4)
abbrev I (m : ℕ) := (Fin m × Fin 8) ⊕ Fin 1
variable {m : ℕ}

def P : I m := .inr 0
def leg (i : Fin m) (a : Fin 8) : I m := .inl (i,a)

def v : Fin (2*m+4) := ⟨1,by omega⟩
def t (i : Fin m) : Fin (2*m+4) := ⟨i.val+2,by omega⟩
def y : Fin (2*m+4) := ⟨m+2,by omega⟩
def w : Fin (2*m+4) := ⟨m+3,by omega⟩
def x (i : Fin m) : Fin (2*m+4) := ⟨i.val+m+4,by omega⟩

def tail (i : Fin m) : Fin 8 → V m :=
  ![.inl (x i),.inr (i,0),.inl (x i),.inr (i,1),.inl y,.inr (i,2),.inl v,.inl (x i)]

def tip (i : Fin m) : Fin 8 → V m :=
  ![.inr (i,0),.inl y,.inr (i,1),.inl w,.inr (i,2),.inl (t i),.inr (i,3),.inr (i,3)]

def rows : I m → List (V m)
  | .inl (i,a) => [tail i a,tip i a]
  | .inr _ => (List.finRange (2*m+4)).map Sum.inl

theorem main_length : (rows (m := m) P).length = 2*m+4 := by simp [P,rows]

theorem different (i : Fin m) (a : Fin 8) : tail i a ≠ tip i a := by
  fin_cases a <;> simp [tail,tip]

theorem valid (j : I m) : rows j ≠ [] ∧ (rows j).Nodup := by
  rcases j with ⟨i,a⟩ | b
  · simp [rows,different]
  have size := main_length (m := m)
  exact ⟨fun eq => by change rows P = [] at eq; rw [eq,List.length_nil] at size; omega,
    (List.nodup_finRange _).map Sum.inl_injective⟩

theorem distinct : Function.Injective (rows (m := m)) := by
  have away (i : Fin m) (a : Fin 8) (b : Fin 1) : rows (leg i a) ≠ rows (.inr b) := by
    intro e
    have len := congrArg List.length e
    simp [leg,rows] at len
  rintro (⟨i,a⟩ | b) (⟨j,c⟩ | d) e
  · fin_cases a <;> fin_cases c <;> simp [rows,tail,tip,v,x] at e ⊢ <;> grind
  · exact (away _ _ _ e).elim
  · exact (away _ _ _ e.symm).elim
  exact congrArg Sum.inr (Subsingleton.elim ..)

theorem mass : (∑ i : I m, (rows i).length) = 18*m+4 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [rows]
  omega

theorem rank {k : ℕ} {Z : Type*} [DecidableEq Z]
    (f : Fin k → Z) (injective : Function.Injective f) (i : Fin k) :
    ((List.finRange k).map f).idxOf (f i) = i.val := by
  have inside := List.idxOf_lt_length_of_mem (List.mem_finRange i)
  have imageInside : (List.finRange k).idxOf i < ((List.finRange k).map f).length := by
    simpa only [List.length_map] using inside
  have rank := ((List.nodup_finRange k).map injective).idxOf_getElem
    (i := (List.finRange k).idxOf i) imageInside
  rw [List.getElem_map, List.getElem_idxOf inside, List.idxOf_finRange] at rank
  exact rank

theorem main_order {a b : V m} :
    Before rows P a b ↔ ∃ i j : Fin (2*m+4), a = .inl i ∧ b = .inl j ∧ i.val < j.val := by
  have idx (i : Fin (2*m+4)) : @List.idxOf (V m) instBEqOfDecidableEq (.inl i) (rows P) = i.val :=
    rank (Sum.inl : Fin (2*m+4) → V m) Sum.inl_injective i
  have on (i : Fin (2*m+4)) : (Sum.inl i : V m) ∈ rows P :=
    List.mem_map_of_mem (List.mem_finRange _)
  constructor
  · rintro ⟨ha,hb,lt⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨i,j,rfl,rfl,by rwa [idx,idx] at lt⟩
  rintro ⟨i,j,rfl,rfl,lt⟩
  exact ⟨on _,on _,by rwa [idx,idx]⟩

theorem step {i : Fin m} {d : Fin 8} {a b} :
    Before rows (leg i d) a b ↔ a = tail i d ∧ b = tip i d := by
  have ne := different i d
  simp only [SourceAudit.BeforeIn,leg,rows,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨rfl|rfl,rfl|rfl,lt⟩ <;> simp_all
  rintro ⟨rfl,rfl⟩
  simp [ne,Ne.symm ne]

end OnlineReachabilityPreservers.Fountain
