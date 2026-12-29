import PairFour.Middle
open Finset
namespace WA.Exec.Demand
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

abbrev Proposal := Four.Proposal

/-- Pay short paths outright. Above the short threshold, equality at
the real cutoff n/q⁴ belongs to the long class (v5, pp. 9–10). -/
def order (N : Network V) (q : ℕ) (p : V × V) : Nine.Order V :=
  let F := initial N (q^2)
  match Pair.route N F p.1 p.2 with
  | none => ⟨∅,∅,∅⟩
  | some r =>
    if r.count ≤ n/q^5 ∨ r.count*q^4 < n then
      if r.count ≤ 2*(n/q^5) then ⟨r.edges \ F,∅,∅⟩ else Nine.ends F p.1 p.2 r.edges (n/q^5)
    else ⟨∅,∅,∅⟩

def base (N : Network V) (P : Finset (V × V)) (q : ℕ) :=
  initial N (q^2) ∪ P.biUnion (fun p => (order N q p).edges)

def trial (N : Network V) (P : Finset (V × V)) (q : ℕ) (R : Proposal V) :=
  base N P q ∪ (Two.forest N R.1 ∪ Four.links N (initial N (q^2)) (n/q^4) R.2)

theorem order_spec (N : Network V) (q : ℕ) (p : V × V) :
    (order N q p).edges ⊆ N.E ∧ #(order N q p).edges ≤ 2*(n/q^5) := by
  obtain ⟨inc,sz,_⟩ := Nine.prepare_spec N (initial_spec N (q^2)).2.1 (n/q^5) p
  unfold order
  unfold Nine.prepare at inc sz
  dsimp only
  cases e : Pair.route N (initial N (q^2)) p.1 p.2 with
  | none => simp
  | some r =>
    rw [e] at inc sz
    dsimp only at inc sz ⊢
    split
    · exact ⟨inc,sz⟩
    simp

theorem base_spec (N : Network V) (hp : #P ≤ q^7) :
    base N P q ⊆ N.E ∧ #(base N P q) ≤ 3*n*q^2 := by
  obtain ⟨_,hl,sf⟩ := initial_spec N (q^2)
  have pl := order_spec N q
  refine ⟨union_subset hl.1 (biUnion_subset.mpr (fun p _ => (pl p).1)),?_⟩
  have count : #(P.biUnion (fun p => (order N q p).edges)) ≤ #P*(2*(n/q^5)) :=
    card_biUnion_le.trans (by simpa using sum_le_card_nsmul P (fun p => #(order N q p).edges) (2*(n/q^5)) (fun p _ => (pl p).2))
  have b := WA.price (q := q^5) (m := n) (d := q^2) (hp.trans (by apply le_of_eq; ring))
  apply (card_union_le ..).trans
  apply (Nat.add_le_add sf count).trans
  rw [show #P*(2*(n/q^5)) = 2*(#P*(n/q^5)) by ring,mul_assoc 3]
  omega

theorem trial_sub (N : Network V) (hp : #P ≤ q^7) (R : Proposal V) :
    trial N P q R ⊆ N.E :=
  union_subset (base_spec N hp).1 (union_subset (Two.forest_spec N R.1).1
    (Four.links_spec N _ _ R.2).1)

theorem trial_size (N : Network V) (hp : #P ≤ q^7) (R : Proposal V) :
    #(trial N P q R) ≤ #R.1*n + (3*n*q^2 + #R.2^2*(n/q^4)) :=
  (card_union_le ..).trans ((Nat.add_le_add (base_spec N hp).2
    ((card_union_le ..).trans (Nat.add_le_add (Two.forest_spec N R.1).2.1
      (Four.links_spec N _ _ R.2).2))).trans (by apply le_of_eq; ring))

end WA.Exec.Demand
