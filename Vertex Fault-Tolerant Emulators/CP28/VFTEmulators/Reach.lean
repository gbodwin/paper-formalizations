import VFTEmulators.Expansion
import VFTEmulators.Cover
import VFTEmulators.Rate
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section

variable {I A V : Type*} [DecidableEq V] {H : Graph V} {x y : V}
    {F S : Finset V} {t : ℕ}

def pick [Fintype I] (f : I → Option A) := (univ.toList.filterMap f).head?

theorem pick_some [Fintype I] {f : I → Option A} {a : A} (h : pick f = some a) :
    ∃ i, f i = some a := by
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  exact ⟨i,hi⟩

theorem pick_none [Fintype I] {f : I → Option A} (h : pick f = none) (i : I) :
    f i = none := by
  cases eq : f i with
  | none => rfl
  | some a =>
    have m : a ∈ univ.toList.filterMap f := List.mem_filterMap.mpr ⟨i,by simp,eq⟩
    rw [List.head?_eq_none_iff.mp h] at m
    contradiction

def Reach (H : Graph V) (F : Finset V) (x y : V) (t : ℕ) (S : Finset V) :=
  ∃ j ≤ t, Trace (hop H) x y j S ∧ Disjoint S F

theorem reachable :
    dist H unitW F x y ≤ t ↔ ∃ S, Reach H F x y t S := by
  constructor
  · intro le
    obtain ⟨j,eq,path⟩ := attained (fun _ _ _ => unit_nat)
      (le.trans_lt (ENNReal.natCast_lt_top _))
    obtain ⟨m,e,S,p,dis⟩ := expand_input path
    rw [eq,e] at le
    exact ⟨S,m,by exact_mod_cast le,p,dis⟩
  rintro ⟨S,m,le,p,dis⟩
  exact (hop_realize p dis).trans (by exact_mod_cast le)

def extend (H : Graph V) (_F : Finset V) (x : V) (p : V × Finset V) :=
  if x ≠ p.1 ∧ s(x,p.1) ∈ H then some (insert x p.2) else none

def lookup (L : List (V × Finset V)) (x : V) :=
  (L.filterMap fun p => if p.1 = x then some p.2 else none).head?

theorem lookup_ok {L : List (V × Finset V)} (h : lookup L x = some S) : (x,S) ∈ L := by
  obtain ⟨⟨u,T⟩,m,e⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  simp at e
  obtain ⟨rfl,rfl⟩ := e
  exact m

theorem lookup_miss {L : List (V × Finset V)} (h : lookup L x = none) : (x,S) ∉ L := by
  intro m
  have z := List.head?_eq_none_iff.mp h
  have q := List.mem_filterMap.mpr (show ∃ a ∈ L, (if a.1 = x then some a.2 else none) = some S
    from ⟨(x,S),m,by simp⟩)
  rw [z] at q
  contradiction

abbrev Row (V : Type*) := List (V × Finset V)

def cell (H : Graph V) (F : Finset V) (y : V) (L : Row V) (x : V) : Option (V × Finset V) :=
  if x ∈ F then none else if x = y then some (x,{x}) else
    ((L.filterMap (extend H F x)).head?).map (x,·)

variable [Fintype V]

/-- Only one support per reachable vertex is kept at each layer. -/
def row (H : Graph V) (F : Finset V) (y : V) : ℕ → Row V
  | 0 => if y ∈ F then [] else [(y,{y})]
  | t+1 => let old := row H F y t
           univ.toList.filterMap (cell H F y old)

theorem row_size (H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    (row H F y t).length ≤ Fintype.card V := by
  cases t with
  | zero =>
    have : Nonempty V := ⟨y⟩
    have pos := Fintype.card_pos (α := V)
    simp only [row]; split <;> simp; omega
  | succ =>
    rw [row]
    apply le_trans (List.length_filterMap_le ..); simp

theorem row_correct (H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    (∀ x S, (x,S) ∈ row H F y t → Reach H F x y t S) ∧
    (∀ x S, Reach H F x y t S → ∃ T, (x,T) ∈ row H F y t) := by
  induction t with
  | zero =>
    constructor
    · intro x S h
      simp only [row] at h
      split at h
      · contradiction
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨0,le_rfl,.nil _,by simp_all⟩
    rintro x S ⟨j,le,p,dis⟩
    cases p with
    | nil => simp_all [row]
    | cons he _ => obtain ⟨_,rfl,_⟩ := he; omega
  | succ t ih =>
    rw [row]
    constructor
    · intro x S h
      obtain ⟨u,_,he⟩ := List.mem_filterMap.mp h
      unfold cell at he
      split at he
      · contradiction
      rename_i free
      split at he
      · simp at he
        obtain ⟨rfl,rfl⟩ := he
        subst y
        exact ⟨0,Nat.zero_le _,.nil _,by simpa⟩
      obtain ⟨T,hit,e⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨⟨z,Q⟩,m,a⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hit)
      obtain ⟨j,le,p,dis⟩ := ih.1 z Q m
      simp [extend] at a
      obtain ⟨edge,rfl⟩ := a
      cases e
      refine ⟨1+j,by omega,?_,by simp [dis,free]⟩
      have mz := (hop_info p).1
      rw [show insert x Q = ({x,z} : Finset V) ∪ Q by ext; simp; grind]
      exact .cons ⟨edge,rfl,rfl⟩ p
    rintro x S ⟨j,le,p,dis⟩
    have free := disjoint_left.mp dis (hop_info p).1
    suffices ∃ T, cell H F y (row H F y t) x = some (x,T) by
      obtain ⟨T,ht⟩ := this
      exact ⟨T,List.mem_filterMap.mpr ⟨x,by simp,ht⟩⟩
    by_cases same : x = y
    · subst y; simp [cell,free]
    cases p with
    | nil => contradiction
    | @cons x z y m l R U a q =>
      obtain ⟨edge,rfl,rfl⟩ := a
      obtain ⟨T,mem⟩ := ih.2 z U ⟨l,by omega,q,(disjoint_union_left.mp dis).2⟩
      have hit : insert x T ∈ (row H F y t).filterMap (extend H F x) :=
        List.mem_filterMap.mpr ⟨(z,T),mem,by simp [extend,edge.1,edge.2]⟩
      rw [cell,ite_eq_right free,ite_eq_right same]
      cases eq : ((row H F y t).filterMap (extend H F x)).head? with
      | none => rw [List.head?_eq_none_iff.mp eq] at hit; contradiction
      | some U => exact ⟨U,rfl⟩

end
end VFTEmulators.Dual
