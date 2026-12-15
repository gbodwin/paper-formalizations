import OnlineReachabilityPreservers.MapleSubsets

/-! Two nominated subsets per support, with no repetitions between chosen supports. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

def pair (f g : Finset V → Finset V) (e : Finset V) : Finset (Finset V) := {f e,g e}

def Separate (P : Finset (Finset V)) (f g : Finset V → Finset V) : Prop :=
  ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → Disjoint (pair f g e) (pair f g e')

variable {f g : Finset V → Finset V}

theorem unique : Separate P f g ↔ ∀ s, (uses (pair f g) P s).card ≤ 1 := by
  constructor
  · intro sep s
    apply card_le_one.mpr
    intro e he e' he'
    obtain ⟨m,h⟩ := mem_filter.mp he
    obtain ⟨m',h'⟩ := mem_filter.mp he'
    exact Classical.byContradiction fun ne => disjoint_left.mp (sep e m e' m' ne) h h'
  intro h e m e' m' ne
  apply disjoint_left.mpr
  intro s on on'
  exact ne (card_le_one.mp (h s) e (mem_filter.mpr ⟨m,on⟩) e' (mem_filter.mpr ⟨m',on'⟩))

def Nominated (F : Finset (Finset V)) (f g : Finset V → Finset V) (q b : ℕ) : Prop :=
  ∀ e ∈ F, f e ⊆ e ∧ g e ⊆ e ∧ q < (f e).card ∧ q < (g e).card ∧
    (f e).card + (g e).card ≤ b

theorem pair_rules (width : ∀ e ∈ F, e.card ≤ b) (pick : Nominated F f g q b) :
    Rules F (pair f g) q b 1 := by
  refine ⟨?_,?_,?_,by decide⟩
  · intro e m
    obtain ⟨le,_,lo,_⟩ := pick e m
    exact ⟨lo.trans_le (card_le_card le),width e m⟩
  · intro e m s on
    obtain ⟨a,c,u,v,_⟩ := pick e m
    rcases mem_insert.mp on with rfl|h
    · exact ⟨a,u⟩
    rw [mem_singleton.mp h]
    exact ⟨c,v⟩
  intro e m
  have h := (pick e m).2.2.2.2
  rw [mul_one,pair]
  by_cases eq : f e = g e
  · rw [eq] at h ⊢
    simp
    omega
  rw [sum_insert (by simpa using eq),sum_singleton]
  exact h

theorem of_pairs (width : ∀ e ∈ F, e.card ≤ b) (pick : Nominated F f g q b) {M : ℕ}
    (bound : ∀ P ⊆ F, (∀ v, (Larch.star P v).card ≤ 96*d) → Separate P f g →
      6*(P.card*b) ≤ 5*M*d) : Limited F M q d :=
  ⟨_,b,1,pair_rules width pick,fun P part h => bound P part h.1 (unique.mpr h.2)⟩

end OnlineReachabilityPreservers.Maple
