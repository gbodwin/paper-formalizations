import Restoration

/- Independent restatements of the quantifiers that most affect scope.
Use the clean build output, not the development directory. -/

open Restoration Finset

variable {V E : Type} [DecidableEq E] {G : Graph V E} {p : Path G}
variable {D F : Finset E} {x y : V} {d : ℝ} {f q r i j k : ℕ}

-- No hidden original failure set or disjointness assumption.
example : p.Replacement f i j ↔
    ∃ U : Finset E, U.card ≤ f ∧
      (∀ a, i ≤ a → a < j → Disjoint (p.link a) U) ∧
      ∀ ⦃w S⦄, Walk G (p.atV i) (p.atV j) w S → Disjoint S U →
        p.coord j - p.coord i ≤ w := Iff.rfl

example (h : Restorable f q r) : Restorable f (q+1) r ∧ Restorable f q (r+1) :=
  remark11 h

example (v : Bound G F x y d) (w : Bound G D x y d) (A : Finset E) :
    Bound G ((D \ A) ∪ A.biUnion (neighbors G F x y d)) x y d := lemma20 v w A

-- No assumption about the fraction of light intervals, no minimum set.
example (u : UnitWeights G) (v : p.Valid F 0 p.n) (a : Rows p 1) (s : Side) (e : E) :
    (a.appearances s F e).card ≤ 4 := Rows.lemma21 s a v u e

example (v : p.Valid F 0 p.n) (a : Rows p 0) (s : Side) (e : E) :
    (a.appearances s F e).card ≤ 4 := Rows.lemma23 s a v e

example (v : p.Valid F 0 p.n) (a : Rows p 0) (s : Side) :
    (∑ i ∈ range a.m, (a.charges s F i).card) ≤ 4 * F.card :=
  a.corollary22 s v G.nn

-- The actual witness must be a subset and certify both orientations.
example (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (v : p.Valid F i j) :
    let result := Path.result solver H K p i j
    result.1 ⊆ F ∧ p.Valid result.1 i j ∧
    Saturates result.1 (neighbors G F (p.atV i) (p.atV j) (p.width i j)) ∧
    Saturates result.1 (neighbors G F (p.atV j) (p.atV i) (p.width i j)) ∧
    result.2 ≤ F.card + 1 := by
  obtain ⟨sub, ⟨ok, hl, hr⟩, _, hi⟩ := Path.valid_result solver H K v
  exact ⟨sub, ok, hl, hr, hi⟩

example [Fintype E] (v : Bound G F x y d) :
    ∃ D ⊆ F, Bound G D x y d ∧ Saturates D (neighbors G F x y d) ∧
      Saturates D (neighbors G F y x d) := lemma24_exists v

example (H : Distances G F) (K : Distances G ∅) {e b : E} (he : e ∈ F) (hb : b ∈ F) :
    baseTest H K x y d e b ↔ Base G F x y d e b := (lemma25 H K hb he).symm

example (hf : 0 < f) : ∃ G : Graph (Restoration.Exception.Vertex f) (Restoration.Exception.Edge f),
    ∃ p : Path G, p.n = 1 ∧ p.Replacement f 0 1 ∧ ¬ p.Replacement (f-1) 0 1 :=
  ⟨Restoration.Exception.graph f, Restoration.Exception.direct f,
    Restoration.Exception.exceptional_edge f hf⟩

-- Every integer k in the stated range, an unrestricted deletion budget
-- on every piece, and the paper's precise bound.
example (u : UnitWeights G) (hk : 1 ≤ k) (le : k ≤ f)
    (hp : p.Replacement f 0 p.n) :
    ∃ q, q ≤ 8*k+1 ∧ ∃ c : ℕ → ℕ, c 0 = 0 ∧ c q = p.n ∧
      ∀ t < q, c t ≤ c (t+1) ∧ ∃ D, D.card ≤ f/k ∧ p.Valid D (c t) (c (t+1)) :=
  theorem4_upper u hk le hp

example (hk : 1 ≤ k) (le : k ≤ f) (hp : p.Replacement f 0 p.n) :
    ∃ m, m ≤ 8*k ∧ ∃ c : ℕ → ℕ, c 0 = 0 ∧ c m ≤ p.n ∧
      (∀ t < m, c t < c (t+1) ∧ c (t+1) ≤ p.n ∧
        p.Replacement (f/k) (c t) (c (t+1)-1)) ∧ p.Replacement (f/k) (c m) p.n := by
  obtain ⟨m, cap, ⟨a⟩⟩ := theorem6 hk le hp
  exact ⟨m, cap, a.cut, a.zero, a.last, a.step, a.final⟩

-- Signed subtraction is deliberate. The witness obstructs every
-- nonnegative budget fitting under the signed threshold.
example (hk : 1 ≤ k) (le : k ≤ f) :
    ∃ G : Graph (Gadget.net k (f/k)).V (Gadget.net k (f/k)).E,
      UnitWeights G ∧ (∀ e, G.src e ≠ G.dst e) ∧
      (∀ e d, Step G e (G.src d) (G.dst d) → e = d) ∧
      ∃ p : Path G, p.Replacement f 0 p.n ∧
      ∀ t : ℕ, (t : ℤ) ≤ ((↑(f/k) : ℤ) - 2) → ¬ p.Partition (2*k) t 0 p.n := by
  obtain ⟨u, nl, uniq, good, no⟩ := theorem4_lower f k hk le
  exact ⟨_, u, nl, uniq, _, good, fun t ht partition => no ⟨t,ht,partition⟩⟩

example (hf : 2 ≤ f) : ¬ Restorable f 2 (f-2) := Gadget.proposition12 hf

example (P : ℕ → ℕ → Prop) (start n : ℕ) (lo : start ≤ n) (yes : P start start) :
    ∃ j, start ≤ j ∧ j ≤ n ∧ P start j ∧ (j < n → ¬ P start (j+1)) :=
  ⟨_, Search.endpoint_spec lo yes⟩

example (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (v : p.Valid F 0 p.n) (u : UnitWeights G) (hk : 1 ≤ k) (le : k ≤ F.card) :
    Output p F k 0 (records solver H K p k 0) := theorem7 solver H K u v hk le

example (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)
    (v : p.Valid F 0 p.n) (hk : 1 ≤ k) (le : k ≤ F.card) :
    Output p F k 1 (records solver H K p k 1) := theorem8 solver H K v hk le

-- The path containing the half-arc is arbitrary. Both traversal directions count.
example {z t : ℕ} (a : Path (Gadget.net k r).graph) (hz : z < 2*k)
    (contains : a.Contains (Gadget.net k r).outer (z*(2*Gadget.span r)) (2*Gadget.span r))
    (rep : a.Replacement t 0 a.n) : r ≤ t+1 :=
  Gadget.lemma14_any a hz contains rep

-- The two algorithmic results with only the cited finite matching routine.
variable [DecidableEq V] [Fintype V] [Fintype E] {B : Work.Matching}

example (C : Work.Cited E B) (v : p.Valid F 0 p.n) (u : UnitWeights G)
    (single : ∀ e a, Step G e (G.src a) (G.dst a) → e = a) (hk : 1 ≤ k) :
    let n := Fintype.card V
    let z := Work.execute C p F k 0
    Output p F k 0 z.1 ∧ z.2 ≤ Work.poly B n (n*n) F.card :=
  Work.vertices_faults C v single hk (Nat.zero_le _) (fun _ => u)
    (fun h => (Nat.zero_ne_one h).elim)

example (C : Work.Cited E B) (v : p.Valid F 0 p.n) (s : p.Simple)
    (single : ∀ e a, Step G e (G.src a) (G.dst a) → e = a) (hk : 1 ≤ k) :
    let n := Fintype.card V
    let z := Work.execute C p F k 1
    Output p F k 1 z.1 ∧ z.2 ≤ Work.poly B n (n*n) F.card :=
  Work.vertices_faults C v single hk le_rfl (fun h => (Nat.one_ne_zero h).elim)
    (fun _ => s)

-- Restate the minimum in terms of an actual first-failure split and edge
-- membership. Neither the generator nor its deletion set is assumed in F.
example (b e : E) (hb : b ∈ F) (x y : V) :
    let P := fun t => ∃ u v a c S T, Step G b u v ∧ Walk G x u a S ∧ Disjoint S F ∧
      Walk G v y c T ∧ t = a + G.w b + c ∧ e ∈ S ∪ insert b T
    let z := (Ordered.formula G F x y e b).1
    (∀ t, z = some t → P t) ∧ (∀ t, P t → ∃ r, z = some r ∧ r ≤ t) ∧
    (z = none ↔ ¬ ∃ t, P t) := by
  obtain ⟨a,best⟩ := Ordered.exact_minimum (G := G) hb e x y
  refine ⟨fun t h => (a _ h).2,fun t h => best _ ⟨hb,h⟩,?_⟩
  rw [Ordered.unreachable hb]
  exact not_congr ⟨fun ⟨t,h⟩ => ⟨t,h.2⟩,fun ⟨t,h⟩ => ⟨t,hb,h⟩⟩

example (b e : E) (hb : b ∈ F) (_ : e ∈ D) (_ : p.Valid D i j) :
    let l := Ordered.formula G F (p.atV i) (p.atV j) e b
    let r := Ordered.formula G F (p.atV j) (p.atV i) e b
    (Base G F (p.atV i) (p.atV j) (p.width i j) e b ↔ Ordered.below l (p.width i j)) ∧
    (Base G F (p.atV j) (p.atV i) (p.width i j) e b ↔ Ordered.below r (p.width i j)) ∧
    l.2 + r.2 ≤ 40 * (Fintype.card V + Fintype.card E * Fintype.card E + 1) :=
  Ordered.lemma25_general hb e _ _ _
