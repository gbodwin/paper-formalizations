import ReachabilityPreservers.TreeLP
namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] {G A : Graph V} {s t r : V} {side : Bool} {h : ℕ}

/-- One branch per reachable vertex. Zero steps realize all waits. -/
def arc (G : Graph V) (s t : V) (n : ℕ) : Option (Graph V) :=
  let L := (range (n+1)).filter fun i => t ∈ layer G s i
  if m : L.Nonempty then some (Rounding.link G s (L.min' m) t) else none

theorem arc_spec {n : ℕ} (e : arc G s t n = some A) :
    A ⊆ G ∧ Reach A s t ∧ ∀ i ≤ n, t ∈ layer G s i → A.card ≤ i := by
  let L := (range (n+1)).filter fun i => t ∈ layer G s i
  simp only [arc] at e
  split at e
  next m =>
    obtain ⟨a,b,c⟩ := Rounding.connect G s t (L.min' m)
    rw [← Option.some.inj e]
    exact ⟨a,c (mem_filter.mp (min'_mem L m)).2,fun i l z =>
      b.trans (min'_le _ i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),z⟩))⟩
  contradiction

theorem exists_arc {n i : ℕ} (le : i ≤ n) (m : t ∈ layer G s i) :
    ∃ E, arc G s t n = some E ∧ E.card ≤ i := by
  have b : ((range (n+1)).filter fun j => t ∈ layer G s j).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),m⟩⟩
  have e : arc G s t n = some (Rounding.link G s (((range (n+1)).filter fun j => t ∈ layer G s j).min' b) t) := by
    simp only [arc,b,↓reduceDIte]
  exact ⟨_,e,(arc_spec e).2.2 i le m⟩

def branches (go : V → Tree V) : List V → Tree V
  | [] => .nil
  | v::vs => .fork (go v) (branches go vs)

theorem branches_ok (go : V → Tree V) (vs : List V) (n : ℕ)
    (u : ∀ v, Sound G r A (go v) ∧ Valid h (go v) ∧ size (go v) ≤ n) :
    Sound G r A (branches go vs) ∧ Valid h (branches go vs) ∧
    size (branches go vs) ≤ vs.length*(n+1)+1 := by
  induction vs with
  | nil => exact ⟨trivial,trivial,by simp [branches,size]⟩
  | cons a l ih =>
    refine ⟨⟨(u a).1,ih.1⟩,⟨(u a).2.1,ih.2.1⟩,?_⟩
    rw [branches,size,List.length_cons,Nat.succ_mul]
    have := (u a).2.2
    omega

variable [Fintype V]

def join (G : Graph V) (side : Bool) (s v : V) (child : Tree V) :=
  let n := Fintype.card V
  match (if side then arc G s v n else arc G v s n) with
  | none => Tree.nil
  | some E => Tree.gate E 1 child

def half (G : Graph V) (side : Bool) : ℕ → V → Tree V
  | 0, s => .leaf (side,s)
  | i+1, s => branches (fun v => join G side s v (half G side i v)) (univ : Finset V).sort

def pattern (G : Graph V) (r : V) (h : ℕ) :=
  Tree.fork (half G false h r) (half G true h r)

theorem half_spec (l : links A r (side,s)) (G : Graph V) (h : ℕ) :
    Sound G r A (half G side h s) ∧ Valid h (half G side h s) ∧
    size (half G side h s) ≤ (3*(Fintype.card V+1))^h := by
  induction h generalizing A s with
  | zero => exact ⟨l,trivial,by simp [half,size]⟩
  | succ i ih =>
    let n := Fintype.card V
    let b := (3*(n+1))^i
    have u (v : V) : Sound G r A (join G side s v (half G side i v)) ∧
        Valid (i+1) (join G side s v (half G side i v)) ∧
        size (join G side s v (half G side i v)) ≤ b+1 := by
      simp only [join]
      split
      · exact ⟨trivial,trivial,by simp [size]⟩
      next E e =>
        have step : E ⊆ G ∧ links (A ∪ E) r (side,v) := by
          cases side
          · obtain ⟨a,w,_⟩ := arc_spec (G := G) (s := v) (t := s) (n := n) e
            exact ⟨a,(liftReach subset_union_right w).trans
              (liftReach subset_union_left (show Reach A s r from l))⟩
          obtain ⟨a,w,_⟩ := arc_spec (G := G) (s := s) (t := v) (n := n) e
          exact ⟨a,(liftReach subset_union_left (show Reach A r s from l)).trans
            (liftReach subset_union_right w)⟩
        obtain ⟨m,y,z⟩ := ih step.2
        exact ⟨⟨step.1,m⟩,⟨zero_le_one,le_rfl,y⟩,Nat.succ_le_succ z⟩
    obtain ⟨a,m,y⟩ := branches_ok _ (univ : Finset V).sort _ u
    refine ⟨a,m,y.trans ?_⟩
    rw [length_sort,card_univ,pow_succ]
    change n*(b+1+1)+1 ≤ b*(3*(n+1))
    have pos : 1 ≤ b := by unfold b; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith

theorem pattern_spec (G : Graph V) (r : V) (h : ℕ) :
    Sound G r ∅ (pattern G r h) ∧ Valid h (pattern G r h) ∧
    size (pattern G r h) ≤ 2*(3*(Fintype.card V+1))^h+1 := by
  obtain ⟨a,m,b⟩ := half_spec (A := ∅) (r := r) (s := r) (side := false)
    (show Reach ∅ r r from .refl) G h
  obtain ⟨u,y,w⟩ := half_spec (A := ∅) (r := r) (s := r) (side := true)
    (show Reach ∅ r r from .refl) G h
  exact ⟨⟨a,u⟩,⟨m,y⟩,by rw [pattern,size]; omega⟩
end ReachabilityPreservers.MDGC
