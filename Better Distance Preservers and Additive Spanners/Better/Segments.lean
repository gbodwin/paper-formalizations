import Better.Correctness
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y c : V} {n r : ℕ}

structure Piece (V : Type*) where
  a : ℕ
  b : ℕ
  center : V

variable {w : Walk (arcs G) x y n} {C : Set V} {R : V → ℕ}

structure Legal (w : Walk (arcs G) x y n) (C : Set V) (R : V → ℕ) (q : Piece V) : Prop where
  selected : q.center ∈ C
  start : w.atV q.a ∈ ball G q.center (R q.center)
  nonempty : q.a < q.b
  bound : q.b ≤ n
  contains : ∀ j, q.a ≤ j → j ≤ q.b → w.atV j ∈ ball G q.center (2*R q.center)
  maximal : q.b < n → w.atV (q.b+1) ∉ ball G q.center (2*R q.center)

theorem doubled (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (a : w.atV i ∈ ball G c r)
    (close : j ≤ i+r ∧ i ≤ j+r) : w.atV j ∈ ball G c (2*r) := by
  apply in_ball.mpr
  apply combine (in_ball.mp a) (b := r) _ (by omega)
  rcases le_total i j with le|le
  · rw [segment_distance h w le hj]
    exact ENat.natCast_le_natCast.mpr (by omega)
  rw [SimpleGraph.edist_comm,segment_distance h w le hi]
  exact ENat.natCast_le_natCast.mpr (by omega)

theorem Legal.long {q : Piece V} (a : Legal w C R q) (h : G.edist x y = n) (endlt : q.b < n) :
    q.a + R q.center ≤ q.b := by
  by_contra! bad
  have := a.nonempty
  exact a.maximal endlt (doubled h w (by omega) endlt a.start (by omega))

theorem Legal.distinct {q t : Piece V} (a : Legal w C R q) (b : Legal w C R t)
    (h : G.edist x y = n) (order : q.b ≤ t.a) : q.center ≠ t.center := by
  intro eq
  have s := b.start
  rw [← eq] at s
  have i := a.nonempty
  have j := b.nonempty
  have k := b.bound
  have interval : t.a-q.a ≤ 2*R q.center := by
    have d := in_ball.mp a.start
    rw [SimpleGraph.edist_comm] at d
    have e := combine d (in_ball.mp s) (show R q.center + R q.center ≤ 2*R q.center by omega)
    rw [segment_distance h w (by omega) (by omega)] at e
    exact ENat.natCast_le_natCast.mp e
  apply a.maximal (by omega)
  by_cases near : q.b+1 ≤ q.a+R q.center
  · exact doubled h w (by omega) (by omega) a.start (by omega)
  exact doubled h w (by omega) (by omega) s (by omega)

theorem make_piece (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (pos : ∀ v ∈ C, 0 < R v) {i : ℕ} (hi : i < n)
    (hit : ∃ v ∈ C, w.atV i ∈ ball G v (R v)) :
    ∃ q, Legal w C R q ∧ q.a = i := by
  classical
  obtain ⟨v,hv,core⟩ := hit
  let A := fun b => ∀ j, i ≤ j → j ≤ b → w.atV j ∈ ball G v (2*R v)
  have first : A (i+1) := by
    intro j ij jl
    have := pos v hv
    exact doubled h w hi.le (by omega) core (by omega)
  let b := Nat.findGreatest A n
  have inside : A b := Nat.findGreatest_spec hi first
  have ib : i < b := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P := A) (show b < i+1 by omega) hi first
  refine ⟨⟨i,b,v⟩,⟨hv,core,ib,Nat.findGreatest_le _,inside,?_⟩,rfl⟩
  change b < n → w.atV (b+1) ∉ ball G v (2*R v)
  intro bn edge
  apply Nat.findGreatest_is_greatest (P := A) (show b < b+1 by omega) bn
  intro j ij jb
  rcases (show j ≤ b ∨ j = b+1 by omega) with le|rfl
  · exact inside j ij le
  exact edge

def Ordered (Q : Finset (Piece V)) :=
  ∀ q ∈ Q, ∀ t ∈ Q, q ≠ t → q.b ≤ t.a ∨ t.b ≤ q.a

theorem segment_list (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (pos : ∀ v ∈ C, 0 < R v)
    (hit : ∀ i ∈ missing H w, ∃ v ∈ C, w.atV i ∈ ball G v (R v))
    (T : Finset ℕ) (sub : T ⊆ missing H w) :
    ∃ Q : Finset (Piece V), (∀ q ∈ Q, Legal w C R q ∧ q.a ∈ T) ∧
      Ordered Q ∧ ∀ i ∈ T, ∃ q ∈ Q, q.a ≤ i ∧ i < q.b := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T; exact ⟨∅,by simp,by simp [Ordered],by simp⟩
    let i := T.min' ne
    have hi : i ∈ T := min'_mem T ne
    obtain ⟨q,a,start⟩ := make_piece h w pos (mem_missing.mp (sub hi)).1 (hit i (sub hi))
    let U := T.filter (fun j => q.b ≤ j)
    have ss : U ⊆ T := filter_subset _ _
    have iq : i < q.b := start ▸ a.nonempty
    have proper : U ⊂ T := (ssubset_iff_of_subset ss).mpr
      ⟨i,hi,fun m => iq.not_ge (mem_filter.mp m).2⟩
    obtain ⟨Q,legal,ord,cover⟩ := ih U proper (Subset.trans ss sub)
    have later (t) (ht : t ∈ Q) : q.b ≤ t.a := (mem_filter.mp (legal t ht).2).2
    refine ⟨insert q Q,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ⟨a,by rwa [start]⟩
      exact ⟨(legal t ht).1,ss (legal t ht).2⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl|huQ <;> rcases mem_insert.mp hv with rfl|hvQ
      · contradiction
      · exact Or.inl (later _ hvQ)
      · exact Or.inr (later _ huQ)
      exact ord u huQ v hvQ ne
    · intro j hj
      by_cases jb : q.b ≤ j
      · obtain ⟨t,ht,z⟩ := cover j (mem_filter.mpr ⟨hj,jb⟩)
        exact ⟨t,mem_insert_of_mem ht,z⟩
      exact ⟨q,mem_insert_self _ _,by rw [start]; exact min'_le _ _ hj,lt_of_not_ge jb⟩
end Better.Balls

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V} {n : ℕ}
  {B : Set (V × ℕ)} {C : Set V} {R : V → ℕ}

/-- Lemma 18 with a separate core and surrounding cluster. Every interior
segment has length at least its assigned radius. -/
theorem lemma_eighteen (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (avoid : ∀ i < n, ∀ c r, (c,r) ∈ B → w.atV i ∈ ball G c r →
      w.atV (i+1) ∈ ball G c r → H.Adj (w.atV i) (w.atV (i+1)))
    (pos : ∀ v ∈ C, 0 < R v)
    (cover : ∀ u, (∃ v ∈ C, u ∈ ball G v (R v)) ∨ ¬Free G B u) :
    ∃ Q : Finset (Piece V), (∀ q ∈ Q, Legal w C R q ∧ q.a ∈ missing H w) ∧
      Ordered Q ∧ (∀ i ∈ missing H w, ∃ q ∈ Q, q.a ≤ i ∧ i < q.b) ∧
      (∀ q ∈ Q, q.b < n → q.a + R q.center ≤ q.b) ∧
      Set.InjOn Piece.center (Q : Set (Piece V)) := by
  have hit (i) (hi : i ∈ missing H w) : ∃ v ∈ C, w.atV i ∈ ball G v (R v) := by
    apply (cover _).resolve_right
    apply not_not.mpr
    intro c r hc e
    obtain ⟨lt,miss⟩ := mem_missing.mp hi
    exact miss (avoid i lt c r hc (in_ball.mpr e.le) (inner_step e (mem_arcs.mp (w.step i lt))))
  obtain ⟨Q,legal,ord,cov⟩ := segment_list h w pos hit _ (Subset.refl _)
  refine ⟨Q,legal,ord,cov,fun q hq => (legal q hq).1.long h,?_⟩
  intro a ha b hb eq
  by_contra ne
  rcases ord a ha b hb ne with le|le
  · exact (legal a ha).1.distinct (legal b hb).1 h le eq
  exact (legal b hb).1.distinct (legal a ha).1 h le eq.symm
end Better.Balls
