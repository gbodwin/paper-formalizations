import Better.Sides
namespace Better.Balls
open Finset
abbrev Ledger (V : Type*) := V → Finset (V × V)

/-- An upper bound on the cost of a walk using the initialized graph
and the outstanding shortcuts, charged their original G-distances. -/
inductive Price {V : Type*} (G H : SimpleGraph V) (P : Ledger V) : V → V → ℕ → Prop
  | real {x y n} (h : H.edist x y ≤ (n : ℕ)) : Price G H P x y n
  | ticket {x y c n} (mem : (x,y) ∈ P c) (d : G.edist x y = (n : ℕ)) : Price G H P x y n
  | rev {x y n} (p : Price G H P x y n) : Price G H P y x n
  | add {x y z i j k} (p : Price G H P x y i) (q : Price G H P y z j)
      (h : i+j ≤ k) : Price G H P x z k

variable {V : Type*} {P P' : Ledger V} {G H J : SimpleGraph V} {x y : V} {n : ℕ}

theorem Price.mono (p : Price G H P x y n) (sub : P ≤ P') : Price G H P' x y n := by
  induction p with
  | real h => exact .real h
  | ticket m d => exact .ticket (sub _ m) d
  | rev _ ih => exact .rev ih
  | add _ _ h i j => exact .add i j h

theorem Price.zero : Price G H P x x 0 := .real (by simp)

theorem Price.weaken (p : Price G H P x y n) {k : ℕ} (le : n ≤ k) : Price G H P x y k :=
  .add p .zero le

theorem Price.realize (p : Price G H P x y n) (base : H ≤ J)
    (pay : ∀ c, ∀ q ∈ P c, J.edist q.1 q.2 ≤ G.edist q.1 q.2) :
    J.edist x y ≤ n := by
  induction p with
  | real h => exact (SimpleGraph.edist_anti base).trans h
  | ticket m d => exact (pay _ _ m).trans d.le
  | rev _ ih => rwa [SimpleGraph.edist_comm]
  | add _ _ h i j => exact combine i j h

variable [Fintype V] {a b D E K F Q₀ Z : ℕ} {I : Initial G H a b D E K F Q₀ Z}

def Initial.Valid (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) :=
  ∀ c, ∀ p ∈ P c, c ∈ I.C ∧
    ∃ (m : ℕ) (v : Walk (arcs G) p.1 p.2 m), G.edist p.1 p.2 = m ∧
      ∀ j, j ≤ m → v.atV j ∈ ball G c (2*I.R c)

def Initial.Hit (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (c z : V) :=
  ∃ v ∈ ball G c (2*I.R c), ∃ d ∈ I.C, z ∈ ball G d (2*I.R d) ∧
    ∃ u ∈ ball G d (2*I.R d), ∃ m : ℕ, G.edist u v = m ∧ Price G H P u v m

noncomputable def Initial.score (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) (c : V) :
    Finset V := by
  classical exact univ.filter (I.Hit P c)

theorem Initial.scored {c z : V} : z ∈ I.score P c ↔ I.Hit P c z := by
  classical simp [Initial.score]

theorem Initial.score_mono (I : Initial G H a b D E K F Q₀ Z) (c : V) (sub : P ≤ P') :
    I.score P c ⊆ I.score P' c := by
  intro z h
  obtain ⟨v,hv,d,hd,hz,u,hu,m,e,path⟩ := Initial.scored.mp h
  exact Initial.scored.mpr ⟨v,hv,d,hd,hz,u,hu,m,e,path.mono sub⟩

namespace Track
variable (t : Track I x y n) {q s : Piece V}

noncomputable def tickets (c : V) : Finset (V × V) := by
  classical
  exact (t.Q.filter (fun q => q.center = c)).image (fun q => (t.w.atV q.a,t.w.atV q.b))

noncomputable def buy (P : Ledger V) : Ledger V := by
  classical exact fun c => P c ∪ t.tickets c

theorem has_ticket (c : V) (p : V × V) :
    p ∈ t.tickets c ↔ ∃ q ∈ t.Q, q.center = c ∧ (t.w.atV q.a,t.w.atV q.b) = p := by
  classical simp [tickets,and_assoc]

theorem bought (P : Ledger V) (c : V) (p : V × V) :
    p ∈ t.buy P c ↔ p ∈ P c ∨ p ∈ t.tickets c := by
  classical simp [buy]

theorem buy_mono (P : Ledger V) : P ≤ t.buy P :=
  fun c _ h => (t.bought P c _).mpr (Or.inl h)

theorem valid_buy (ok : I.Valid P) : I.Valid (t.buy P) := by
  intro c p h
  rcases (t.bought P c p).mp h with old|new
  · exact ok c p old
  obtain ⟨q,hq,rfl,rfl⟩ := (t.has_ticket c p).mp new
  have z := t.legal q hq
  have := z.nonempty
  exact ⟨z.selected,_,t.w.portion _ _ z.nonempty.le z.bound,
    segment_distance t.dist t.w z.nonempty.le z.bound,
    fun j hj => z.contains (q.a+j) (by omega) (by omega)⟩

theorem exact_after (P : Ledger V) (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n)
    (l : t.Cut i) (r : t.Cut j) :
    Price G H (t.buy P) (t.w.atV i) (t.w.atV j) (j-i) := by
  have paid (q) (hq : q ∈ t.Q) :
      Price G H (t.buy P) (t.w.atV q.a) (t.w.atV q.b) (q.b-q.a+0) := by
    have m := t.legal q hq
    exact .ticket ((t.bought P q.center _).mpr
      (Or.inr ((t.has_ticket _ _).mpr ⟨q,hq,rfl,rfl⟩)))
      (segment_distance t.dist t.w m.nonempty.le m.bound)
  simpa using t.traverse (Price G H (t.buy P)) (fun _ => 0)
    (fun _ => .zero) (fun h k z => .add h k z)
    (fun h => .real (by simp [SimpleGraph.edist_eq_one_iff_adj.mpr h])) paid i j ij jn l r

theorem fixed (P : Ledger V) : Price G H (t.buy P) x y n := by
  simpa only [t.w.first,t.w.last,Nat.sub_zero] using
    t.exact_after P 0 n (Nat.zero_le _) le_rfl t.at_zero t.at_end

/-- Lemma 23, strengthened to every cluster charged on this route. -/
theorem lemma_twenty_three (P : Ledger V) (hq : q ∈ t.Q) (hs : s ∈ t.Q)
    {z : V} (hz : z ∈ I.area s) : z ∈ I.score (t.buy P) q.center := by
  refine Initial.scored.mpr ⟨t.w.atV q.a,t.start_in hq,s.center,
    (t.legal s hs).selected,hz,t.w.atV s.a,t.start_in hs,?_⟩
  have qa := (t.legal q hq).nonempty.le.trans (t.legal q hq).bound
  have sa := (t.legal s hs).nonempty.le.trans (t.legal s hs).bound
  rcases le_total s.a q.a with le|le
  · exact ⟨_,segment_distance t.dist t.w le qa,
      t.exact_after P _ _ le qa (t.at_left hs) (t.at_left hq)⟩
  rw [SimpleGraph.edist_comm]
  exact ⟨_,segment_distance t.dist t.w le sa,
    (t.exact_after P _ _ le sa (t.at_left hq) (t.at_left hs)).rev⟩
end Track
end Better.Balls
