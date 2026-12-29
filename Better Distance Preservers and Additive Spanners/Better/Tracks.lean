import Better.Initialize
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ} {x y : V} {n : ℕ}

structure Track (I : Initial G H a b D E K F Q₀ Z) (x y : V) (n : ℕ) where
  w : Walk (arcs G) x y n
  Q : Finset (Piece V)
  dist : G.edist x y = n
  legal : ∀ q ∈ Q, Legal w I.C I.R q
  starts : ∀ q ∈ Q, q.a ∈ missing H w
  ord : Ordered Q
  cover : ∀ i ∈ missing H w, ∃ q ∈ Q, q.a ≤ i ∧ i < q.b
  inject : Set.InjOn Piece.center (Q : Set (Piece V))

variable {I : Initial G H a b D E K F Q₀ Z}

theorem Initial.track (I : Initial G H a b D E K F Q₀ Z) (pos : 0 < b)
    (fx : Free G I.B x) (fy : Free G I.B y) (h : G.edist x y = n) :
    Nonempty (Track I x y n) := by
  obtain ⟨w,avoid⟩ := lemma_seventeen I.sub I.guardB fx fy h
  obtain ⟨Q,legal,ord,cover,_,inj⟩ :=
    lemma_eighteen h w avoid (fun v hv => (pow_pos pos 3).trans_le (I.radius v hv).1) I.cover
  exact ⟨⟨w,Q,h,fun q hq => (legal q hq).1,fun q hq => (legal q hq).2,ord,cover,inj⟩⟩

namespace Track
variable (t : Track I x y n)
def Cut (i : ℕ) := ∀ q ∈ t.Q, q.b ≤ i ∨ i ≤ q.a

def interval (i j : ℕ) := t.Q.filter (fun q => i ≤ q.a ∧ q.b ≤ j)

theorem at_zero : t.Cut 0 := fun _ _ => Or.inr (Nat.zero_le _)
theorem at_end : t.Cut n := fun q hq => Or.inl (t.legal q hq).bound

theorem at_left {q : Piece V} (hq : q ∈ t.Q) : t.Cut q.a := by
  intro s hs
  by_cases h : s = q
  · subst s; exact Or.inr le_rfl
  exact (t.ord s hs q hq h).imp id (fun z => (t.legal q hq).nonempty.le.trans z)

theorem at_right {q : Piece V} (hq : q ∈ t.Q) : t.Cut q.b := by
  intro s hs
  by_cases h : s = q
  · subst s; exact Or.inl le_rfl
  exact (t.ord s hs q hq h).imp (fun z => z.trans (t.legal q hq).nonempty.le) id

/-- The same traversal applies to the original graph approximation and
to exact virtual shortcuts. Only concatenation and weakening are needed. -/
theorem traverse (cost : V → V → ℕ → Prop) (error : Piece V → ℕ)
    (zero : ∀ v, cost v v 0)
    (add : ∀ {u v z i j k}, cost u v i → cost v z j → i+j ≤ k → cost u z k)
    (edge : ∀ {u v}, H.Adj u v → cost u v 1)
    (bought : ∀ q ∈ t.Q, cost (t.w.atV q.a) (t.w.atV q.b) (q.b-q.a+error q))
    (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) (l : t.Cut i) (r : t.Cut j) :
    cost (t.w.atV i) (t.w.atV j) (j-i + ∑ q ∈ t.interval i j, error q) := by
  classical
  by_cases eq : i = j
  · subst i
    exact add (zero _) (zero _) (by omega)
  by_cases adj : H.Adj (t.w.atV i) (t.w.atV (i+1))
  · have next : t.Cut (i+1) := by
      intro q hq
      have ne : q.a ≠ i := by
        intro e
        have mis := (mem_missing.mp (t.starts q hq)).2
        rw [e] at mis
        contradiction
      have := l q hq
      omega
    have sub : t.interval (i+1) j ⊆ t.interval i j := by
      intro q hq
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h1,by omega,h3⟩
    have later := traverse cost error zero @add @edge bought (i+1) j (by omega) jn next r
    have bound := sum_le_sum_of_subset_of_nonneg (f := error) sub (fun _ _ _ => Nat.zero_le _)
    exact add (edge adj) later (by omega)
  obtain ⟨q,hq,lq,rq⟩ := t.cover i (mem_missing.mpr ⟨by omega,adj⟩)
  have c := l q hq
  have d := r q hq
  have qa : q.a = i := by omega
  have jb : q.b ≤ j := by omega
  have right := traverse cost error zero @add @edge bought q.b j jb jn (t.at_right hq) r
  have sub : insert q (t.interval q.b j) ⊆ t.interval i j := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_filter.mpr ⟨hq,qa.ge,jb⟩
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨h1,by omega,h3⟩
  have out : q ∉ t.interval q.b j := fun h => (t.legal q hq).nonempty.not_ge (mem_filter.mp h).2.1
  have bound := sum_le_sum_of_subset_of_nonneg (f := error) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert out] at bound
  have e := bought q hq
  rw [qa] at e
  exact add e right (by omega)
termination_by j-i
decreasing_by all_goals omega

theorem walk_cost (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) (l : t.Cut i) (r : t.Cut j) :
    H.edist (t.w.atV i) (t.w.atV j) ≤ ↑(j-i + ∑ q ∈ t.interval i j, I.err q.center) := by
  apply t.traverse (fun u v n => H.edist u v ≤ n) (fun q => I.err q.center) _ _ _ _ i j ij jn l r
  · intro v; simp
  · intro u v z i j k h1 h2 h3; exact combine h1 h2 h3
  · intro u v h; simp [SimpleGraph.edist_eq_one_iff_adj.mpr h]
  · intro q hq
    have h := t.legal q hq
    have := h.nonempty
    exact (I.approx _ h.selected).segment (t.w.portion _ _ h.nonempty.le h.bound)
      (fun j hj => h.contains (q.a+j) (by omega) (by omega))
end Track
end Better.Balls
