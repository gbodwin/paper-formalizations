import OnlineReachabilityPreservers.MapleCriterion

/-! Nominating all subsets of one size bounds every codegree at that size. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

def slices (j : ℕ) (e : Finset V) := e.powersetCard j

def Sparse (P : Finset (Finset V)) (D j C : ℕ) : Prop :=
  (∀ v, (Larch.star P v).card ≤ D) ∧
    ∀ s : Finset V, s.card = j → (P.filter (s ⊆ ·)).card ≤ C

theorem sparse_iff : Fits (slices (q+1)) P D C ↔ Sparse P D (q+1) C := by
  constructor
  · intro h
    refine ⟨h.1,fun s eq => ?_⟩
    simpa only [uses,slices,mem_powersetCard,eq,and_true] using h.2 s
  intro h
  refine ⟨h.1, fun s => ?_⟩
  by_cases eq : s.card = q+1
  · simpa only [uses,slices,mem_powersetCard,eq,and_true] using h.2 s eq
  simp [uses,slices,eq]

omit [DecidableEq V] in
theorem slice_rules (range : ∀ e ∈ F, q < e.card ∧ e.card ≤ m) (width : m ≤ b)
    (room : m.choose (q+1)*(q+1) ≤ b*C) (pc : 0 < C) :
    Rules F (slices (q+1)) q b C := by
  refine ⟨fun e h => ⟨(range e h).1,(range e h).2.trans width⟩,?_,?_,pc⟩
  · intro e _ s ms
    obtain ⟨part,eq⟩ := mem_powersetCard.mp ms
    exact ⟨part,eq.symm ▸ Nat.lt_succ_self _⟩
  intro e h
  have same (s) (m : s ∈ slices (q+1) e) : s.card = q+1 := (mem_powersetCard.mp m).2
  rw [sum_congr rfl same,sum_const,smul_eq_mul,slices,card_powersetCard]
  exact (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (range e h).2)).trans room

theorem of_sparse (range : ∀ e ∈ F, q < e.card ∧ e.card ≤ m) (width : m ≤ b)
    (room : m.choose (q+1)*(q+1) ≤ b*C) (pc : 0 < C) {M : ℕ}
    (bound : ∀ P ⊆ F, Sparse P (96*d) (q+1) C → 6*(P.card*b) ≤ 5*M*d) :
    Limited F M q d :=
  ⟨_,b,C,slice_rules range width room pc,fun P part h => bound P part (sparse_iff.mp h)⟩

end OnlineReachabilityPreservers.Maple
