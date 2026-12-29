import PairFour.Trial
open Finset
namespace WA.Exec.Demand
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

def far (N : Network V) (q : ℕ) (p : V × V) :=
  let F := initial N (q^2)
  match Pair.route N F p.1 p.2 with
  | none => ∅
  | some r => if r.count ≤ n/q^5 ∨ r.count*q^4 < n then ∅ else Pair.around F r.nodes

theorem alternatives (N : Network V) (hq : 0 < q) (mem : p ∈ P) :
    let D := order N q p
    let good := fun R => OK N.real (trial N P q R) (4*N.real.W) p
    (∀ R, good R) ∨
    (n ≤ 3*q^2*#(far N q p) ∧ ∀ R : Proposal V, Hit (far N q p) R.1 → good R) ∨
    (n ≤ 6*q^3*#D.lhs ∧ n ≤ 6*q^3*#D.rhs ∧
      ∀ R : Proposal V, Hit D.lhs R.2 → Hit D.rhs R.2 → good R) := by
  let F := initial N (q^2)
  have hl := (initial_spec N (q^2)).2.1
  have inc : F ∪ (order N q p).edges ⊆ base N P q :=
    union_subset_union Subset.rfl (subset_biUnion_of_mem (fun p => (order N q p).edges) mem)
  unfold order at inc ⊢
  unfold far
  dsimp only at inc ⊢
  cases e : Pair.route N (initial N (q^2)) p.1 p.2 with
  | none => exact .inl (fun _ h => (Pair.absent e h).elim)
  | some r =>
    obtain ⟨_,path,_,_⟩ := Pair.route_spec e
    rw [e] at inc
    dsimp only at inc ⊢
    by_cases le : r.count ≤ n/q^5 ∨ r.count*q^4 < n
    · rw [ite_eq_left le] at inc
      rw [ite_eq_left le,ite_eq_left le]
      by_cases h : r.count ≤ 2*(n/q^5)
      · rw [ite_eq_left h] at inc
        refine .inl (fun R _ => ((path.use ?_).mono (inc.trans subset_union_left)).weaken
          (by linarith [N.real.nonneg]))
        intro a ha
        by_cases hf : a ∈ F
        · exact mem_union_left _ hf
        exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hf⟩)
      rw [ite_eq_right h] at inc ⊢
      have cap : r.count ≤ n/q^4 :=
        (Nat.le_div_iff_mul_le (by positivity : 0 < q^4)).mpr
          (Nat.le_of_lt (le.resolve_left (by omega)))
      obtain ⟨l,b,hit⟩ := middle hl path (Nat.lt_of_not_ge h) cap
      have s := scale (m := n) (q := q^5) (k := q^3) (d := q^2) (by positivity) (by ring)
      have sz (w : ℕ) (a : (n/q^5+1)*q^2 ≤ 6*w) : n ≤ 6*q^3*w :=
        s.trans ((Nat.mul_le_mul_left _ a).trans (by apply le_of_eq; ring))
      exact .inr (.inr ⟨sz _ l,sz _ b,fun R u v _ =>
        (hit R.2 u v).mono (union_subset_union inc subset_union_right)⟩)
    refine .inr (.inl ?_)
    rw [ite_eq_right le]
    refine ⟨?_,?_⟩
    · have eq : Pair.around F r.nodes = WA.around F r.nodes := by ext; rw [Nine.near_iff,mem_around]
      change n ≤ 3*q^2*#(Pair.around F r.nodes)
      rw [eq]
      have first : n ≤ r.count*q^4 :=
        Nat.le_of_not_gt (fun small => le (Or.inr small))
      calc
        n ≤ r.count*q^4 := first
        _ = (r.count*q^2)*q^2 := by ring
        _ ≤ (3*#(WA.around F r.nodes))*q^2 :=
          Nat.mul_le_mul_right _ (theorem5 hl path (tight_dist _ _ _))
        _ = 3*q^2*#(WA.around F r.nodes) := by ring
    intro R hit _
    obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp hit
    obtain ⟨u,hu,adj⟩ := Nine.near_iff.mp h
    exact ((viaTree ((Two.forest_spec N R.1).2.2 v hv) path hu (hl.1 adj)).mono
      (subset_union_left.trans subset_union_right)).weaken (by linarith [N.real.nonneg])

end WA.Exec.Demand
