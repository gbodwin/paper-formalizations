import AllFour.Short
open Finset
namespace WA.Exec.Four
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {q : ℕ}
local notation "n" => Fintype.card V

abbrev Proposal (V : Type) := Finset V × Finset V

def trial (N : Network V) (q : ℕ) (R : Proposal V) : Ed V :=
  let F := initial N (q^2)
  Two.forest N R.1 ∪ (F ∪ links N F (n/q^4) R.2)

theorem trial_sub (N : Network V) (q : ℕ) (R : Proposal V) : trial N q R ⊆ N.E :=
  union_subset (Two.forest_spec N R.1).1
    (union_subset (initial_spec N (q^2)).2.1.1 (links_spec N _ _ R.2).1)

theorem trial_size (N : Network V) (q : ℕ) (R : Proposal V) :
    #(trial N q R) ≤ #R.1*n + (n*q^2 + #R.2^2*(n/q^4)) :=
  (card_union_le ..).trans (Nat.add_le_add (Two.forest_spec N R.1).2.1
    ((card_union_le ..).trans (Nat.add_le_add (initial_spec N (q^2)).2.2
      (links_spec N _ _ R.2).2)))

structure Targets (V : Type) where
  far : Finset V
  lhs : Finset V
  rhs : Finset V

def targets (N : Network V) (q : ℕ) (p : V × V) : Targets V :=
  let F := initial N (q^2)
  match Pair.route N F p.1 p.2 with
  | none => ⟨∅,∅,∅⟩
  | some r =>
    if r.count = 0 then ⟨∅,∅,∅⟩
    else if r.count ≤ n/q^4 then
      let D := Nine.ends F p.1 p.2 r.edges 0
      ⟨∅,D.lhs,D.rhs⟩
    else ⟨Pair.around F r.nodes,∅,∅⟩

theorem alternatives (N : Network V) (hq : 0 < q) (p : V × V) :
    let T := targets N q p
    let good := fun R => OK N.real (trial N q R) (4*N.real.W) p
    (∀ R, good R) ∨
    (n ≤ 3*q^2*#T.far ∧ ∀ R : Proposal V, Hit T.far R.1 → good R) ∨
    (q^2 ≤ #T.lhs ∧ q^2 ≤ #T.rhs ∧
      ∀ R : Proposal V, Hit T.lhs R.2 → Hit T.rhs R.2 → good R) := by
  let F := initial N (q^2)
  have hl := (initial_spec N (q^2)).2.1
  unfold targets
  dsimp only
  cases e : Pair.route N (initial N (q^2)) p.1 p.2 with
  | none => exact .inl (fun _ h => (Pair.absent e h).elim)
  | some r =>
    obtain ⟨_,path,_,_⟩ := Pair.route_spec e
    dsimp only
    by_cases zero : r.count = 0
    · rw [zero] at path
      exact .inl (fun _ _ => (path.zero.mono (subset_union_left.trans subset_union_right)).weaken
        (by linarith [N.real.nonneg]))
    rw [ite_eq_right zero]
    by_cases le : r.count ≤ n/q^4
    · rw [ite_eq_left le]
      obtain ⟨a,b,hit⟩ := short hl path (Nat.pos_of_ne_zero zero) le
      exact .inr (.inr ⟨a,b,fun R l w _ => (hit R.2 l w).mono subset_union_right⟩)
    rw [ite_eq_right le]
    refine .inr (.inl ⟨?_,?_⟩)
    · have eq : Pair.around F r.nodes = WA.around F r.nodes := by ext; rw [Nine.near_iff,mem_around]
      change n ≤ 3*q^2*#(Pair.around F r.nodes)
      rw [eq]
      have sz := (Nat.mul_le_mul_right (q^2) (Nat.lt_of_not_ge le)).trans
        (theorem5 hl path (tight_dist _ _ _))
      have s := scale (m := n) (q := q^4) (k := q^2) (d := q^2) (by positivity) (by ring)
      exact s.trans ((Nat.mul_le_mul_left _ sz).trans (by apply le_of_eq; ring))
    intro R hit _
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp hit
    obtain ⟨u,hu,adj⟩ := Nine.near_iff.mp h
    exact ((viaTree ((Two.forest_spec N R.1).2.2 v hv) path hu (hl.1 adj)).mono
      subset_union_left).weaken (by linarith [N.real.nonneg])

end WA.Exec.Four
