import PairEight.Residual
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

def order (N : Network V) (q : ℕ) (p : V × V) := prepare N (initial N q) (n/q^3) p

def base (N : Network V) (P : Finset (V × V)) (q : ℕ) :=
  initial N q ∪ P.biUnion (fun p => (order N q p).edges)

def trial (N : Network V) (P : Finset (V × V)) (q : ℕ) (R : Finset V) :=
  base N P q ∪ (Exec.solve N R).graph

theorem base_spec (N : Network V) (hp : #P ≤ q^4) :
    base N P q ⊆ N.E ∧ #(base N P q) ≤ 3*n*q := by
  obtain ⟨_,hl,sf⟩ := initial_spec N q
  have pl := prepare_spec N hl (n/q^3)
  refine ⟨union_subset hl.1 (biUnion_subset.mpr (fun p _ => (pl p).1)),?_⟩
  have count : #(P.biUnion (fun p => (order N q p).edges)) ≤ #P*(2*(n/q^3)) :=
    card_biUnion_le.trans (by simpa using sum_le_card_nsmul P (fun p => #(order N q p).edges) (2*(n/q^3)) (fun p _ => (pl p).2.1))
  have b := WA.price (q := q^3) (m := n) (d := q) (hp.trans (by apply le_of_eq; ring))
  apply (card_union_le ..).trans
  apply (Nat.add_le_add sf count).trans
  rw [show #P*(2*(n/q^3)) = 2*(#P*(n/q^3)) by ring,mul_assoc 3]
  omega

theorem trial_sub (N : Network V) (hp : #P ≤ q^4) (R : Finset V) :
    trial N P q R ⊆ N.E :=
  union_subset (base_spec N hp).1 (Exec.subset6 N R).1.1

theorem benefits (N : Network V) (hq : 0 < q) (mem : p ∈ P) :
    let D := order N q p
    (∀ R, OK N.real (trial N P q R) (8*N.real.W) p) ∨
    (n ≤ 6*q^2*#D.lhs ∧ n ≤ 6*q^2*#D.rhs ∧
      ∀ R : Finset V, ¬ Disjoint R D.lhs → ¬ Disjoint R D.rhs →
        OK N.real (trial N P q R) (8*N.real.W) p) := by
  let D := order N q p
  have inc : initial N q ∪ D.edges ⊆ base N P q :=
    union_subset_union Subset.rfl (subset_biUnion_of_mem (fun p => (order N q p).edges) mem)
  have h := (prepare_spec N (initial_spec N q).2.1 (n/q^3) p).2.2
  rcases h with ok|⟨a,b,hit⟩
  · exact .inl (fun _ => ok.mono (inc.trans subset_union_left) le_rfl)
  have sz := scale (m := n) (q := q^3) (k := q^2) (d := q) (by positivity) (by ring)
  have le (w : ℕ) (t : (n/q^3+1)*q ≤ 6*w) : n ≤ 6*q^2*w :=
    sz.trans ((Nat.mul_le_mul_left _ t).trans (by apply le_of_eq; ring))
  exact .inr ⟨le _ a,le _ b,fun R hl hr =>
    (hit R hl hr _ (Exec.subset6 N R).1).mono (union_subset_union inc Subset.rfl) le_rfl⟩

theorem trial_spec (N : Network V) (hn : 0 < n) (hq : 0 < q) (hp : #P ≤ q^4) :
    Trial (bern V (rate (q^2) n)) (trial N P q) N.real P (17*n*q) (8*N.real.W) := by
  let μ := bern V (rate (q^2) n)
  refine ⟨trial_sub N hp,?_,?_⟩
  · have m : μ.avg (fun R => (#R:ℝ)) ≤ (q:ℝ)^2 := by
      rw [← Nat.cast_pow]; exact mean_le (q^2) hn
    have core := Eight.core_mean N hq hn m
    have bound := add_le_add (μ.const (#(base N P q):ℝ)).le core
    rw [← Law.add] at bound
    refine le_trans ?_ (bound.trans ?_)
    · exact μ.mono fun R => by unfold trial; exact_mod_cast card_union_le _ _
    have b := Nat.cast_le (α := ℝ) |>.mpr (base_spec N hp).2
    push_cast at b ⊢
    linarith [show (0:ℝ) ≤ n*q by positivity]
  intro p mem
  rcases benefits N hq mem with ok|⟨l,r,hit⟩
  · refine le_trans (by norm_num : (1:ℝ)/49 ≤ 1) (Law.surely _ _ ?_).symm.le
    exact ok
  exact (good_both _ (U := (order N q p).lhs) (T := (order N q p).rhs)
    (sufficient hn l) (sufficient hn r)).trans (μ.prob_mono (fun R e => hit R e.1 e.2))

end WA.Exec.Nine
