import Translate
namespace Steal.Single
open Code

def flags : (n : Nat) → List (Fin n → Bool)
| 0 => [fun _ => false]
| n+1 => (flags n).flatMap fun f =>
    [Fin.cases false f,Fin.cases true f]
theorem flagsAll (n : Nat) : Covers (flags n) := by
  induction n with
  | zero =>
    intro x; rw [flags,List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x
    rw [flags,List.mem_flatMap]
    refine ⟨fun j => x j.succ,ih _,?_⟩
    have e : x = Fin.cases (motive:=fun _ => Bool) (x 0) (fun j : Fin n => x j.succ) := by
      funext j; cases j using Fin.cases <;> rfl
    cases h : x 0 <;> rw [h] at e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr e))
def symbols : List Sym := [none,some true,some false]
theorem symbolsAll : Covers symbols := by rintro (_|(_|_)) <;> simp [symbols]
def alphabet (n : Nat) := symbols.flatMap fun a => [true,false].flatMap fun h =>
  (flags n).flatMap fun f => symbols.map fun o => Cell.mk a h f o
theorem finiteAlphabet (n : Nat) : Covers (alphabet n) := by
  rintro ⟨a,h,f,y⟩
  simp only [alphabet,List.mem_flatMap,List.mem_map]
  exact ⟨a,symbolsAll a,h,by cases h <;> simp,f,flagsAll n f,y,symbolsAll y,rfl⟩

variable {n : Nat}
abbrev Listing (n : Nat) := List (Instr (Cell n))
def origin (n : Nat) (a : Sym) : Cell n := ⟨a,true,fun _ => true,none⟩
abbrev Mode (M : TM) (c : Listing n) := Fin M.states ⊕ Fin (c.length+1)
def pc (M : TM) (c : Listing n) (i : Nat) : Mode M c := .inr ⟨min i c.length,by omega⟩
def modes (M : TM) (c : Listing n) : List (Mode M c) :=
  (List.finRange M.states).map Sum.inl ++ (List.finRange (c.length+1)).map Sum.inr
def step (M : TM) (c : Listing n) : Mode M c → Cell n → Option (Mode M c × Cell n × Dir)
| .inl q,a => match M.action q a.input with
  | .inl _ => some (pc M c 0,origin n a.input,none)
  | .inr (p,b,d) => some (.inl p,blank n b,d)
| .inr j,a => match c[j.val]? with
  | none => none
  | some f => some (pc M c (f a).1,(f a).2)
def link (M : TM) (c : Listing n) : Machine (Cell n) where
  Q := Mode M c
  start := .inl M.initial
  states := modes M c
  complete := by
    rintro (q|q)
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange q))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange q))
  delta := step M c
theorem linked (M : TM) (c : Listing n) : Linked (link M c) (pc M c) 0 c := by
  intro i f e a
  have l := (List.getElem?_eq_some_iff.mp e).choose
  change step M c (pc M c (0+i)) a = some (pc M c (f a).1,(f a).2)
  simp only [pc,step,Nat.zero_add,Nat.min_eq_left (Nat.le_of_lt l),e]
theorem exitHalt (M : TM) (c : Listing n) (x : Cell n) :
    (link M c).delta (pc M c c.length) x = none := by
  change step M c (pc M c c.length) x = none
  simp [pc,step]

def chart (m : Machine (Cell n)) := m.states.flatMap fun q =>
  (alphabet n).map fun a => (q,a,m.delta q a)
theorem chart_ok (m : Machine (Cell n)) (q : m.Q) (a : Cell n) (z) :
    (q,a,z) ∈ chart m ↔ z = m.delta q a := by
  constructor
  · intro h
    obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,e⟩ := List.mem_map.mp mem
    cases e; rfl
  · rintro rfl
    exact List.mem_flatMap.mpr ⟨q,m.complete q,List.mem_map_of_mem (finiteAlphabet n a)⟩
end Steal.Single
