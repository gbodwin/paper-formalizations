import OccRel
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ} [Fintype V]

structure Config (V : Type) (n : ℕ) where
  e : V ≃ Fin n
  q : Table V → Cut V
  U : ℕ
  A : Table V
  α : ℚ
  strong : Bool

structure Tick (V : Type) where
  next : Part V
  score : ℚ
  cost : ℕ
  calls : ℕ

def sample (c : Config V n) (P : Part V) :=
  if c.strong then strongNext c.e (Equiv.refl _) c.q c.U c.A c.α P.f
  else weakNext c.e c.q c.U c.A c.α P.f

def tick (c : Config V n) (P : Part V) : Tick V :=
  let s := sample c P
  let a := labels c.e s.1.1
  let p := compact c.e a.1
  ⟨p.1,s.1.2,s.2+a.2+p.2,if c.strong then P.k*P.k else 1⟩

structure Correct (c : Config V n) (G : Graph V) (Q : Mat V → Cut V) : Prop where
  adj : RefineRun.lift c.A = G.adj
  pos : 0 < c.α
  impl : ∀ D, c.q D = Q (RefineRun.lift D)

noncomputable def price (c : Config V n) (G : Graph V) (Q : Mat V → Cut V) (P : State V) :=
  if c.strong then amount G c.α Q P else singleAmount G c.α Q P

variable [Nonempty V]
noncomputable def track (c : Config V n) (G : Graph V) (Q : Mat V → Cut V) (i : ℕ) :=
  if c.strong then iterate G c.α Q i else walk G c.α Q i

variable {c : Config V n} {G : Graph V} {Q : Mat V → Cut V}

theorem onto (c : Config V n) (G : Graph V) (Q : Mat V → Cut V) (i : ℕ) :
    Function.Surjective (track c G Q i).f := by
  unfold track
  by_cases h : c.strong = true
  · rw [ite_eq_left h]; exact (realized _ _ _ _).1
  · rw [ite_eq_right h]; exact (realized _ _ _ _).2

theorem size_eq (P : Part V) {i : ℕ} (h : Same P.state (track c G Q i)) :
    P.k = Fintype.card (track c G Q i).J := by
  obtain ⟨u,_⟩ := rename P.onto (onto c G Q i) h
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr u)

theorem take_step (ok : Correct c G Q) (P : Part V) {i : ℕ}
    (h : Same P.state (track c G Q i)) :
    Same (tick c P).next.state (track c G Q (i+1)) ∧
    ((tick c P).score:ℝ) = price c G Q (track c G Q i) ∧
    ((tick c P).score:ℝ) = price c G Q P.state := by
  obtain ⟨u,hu⟩ := rename P.onto (onto c G Q i) h
  have keep (T : State V) (a : ∀ p, (sample c P).1.1 p = true ↔ T.f p.1 = T.f p.2)
      (b : Same T (track c G Q (i+1))) :
      Same (tick c P).next.state (track c G Q (i+1)) := by
    intro x y
    exact (compact_eq c.e (labels c.e (sample c P).1.1).1 x y).trans
      ((labels_eq c.e a x y).trans (b x y))
  change _ ∧ ((sample c P).1.2:ℝ) = _ ∧ ((sample c P).1.2:ℝ) = _
  let : DecidableEq P.state.J := inferInstanceAs (DecidableEq (Fin P.k))
  by_cases hs : c.strong = true
  · have w := strongNext_eq ok.adj ok.pos ok.impl c.e c.U P.state (Equiv.refl (Fin P.k))
    have b : Same (advance G c.α Q P.state) (track c G Q (i+1)) := by
      have z := advance_eq G c.α Q h u hu
      simp only [track,ite_eq_left hs,Uniform.step] at z ⊢
      exact z
    refine ⟨keep _ ?_ b,?_⟩
    · rw [sample,ite_eq_left hs]; exact w.1
    · rw [sample,ite_eq_left hs,price,price,ite_eq_left hs,ite_eq_left hs]
      exact ⟨w.2.trans (amount_eq G c.α Q h u hu),w.2⟩
  · have w := weakNext_eq ok.adj ok.pos ok.impl c.e c.U P.state
    have b : Same (Uniform.grow G c.α Q P.state) (track c G Q (i+1)) := by
      have z := grow_eq G c.α Q h
      simp only [track,ite_eq_right hs,Uniform.next] at z ⊢
      exact z
    refine ⟨keep _ ?_ b,?_⟩
    · rw [sample,ite_eq_right hs]; exact w.1
    · rw [sample,ite_eq_right hs,price,price,ite_eq_right hs,ite_eq_right hs]
      exact ⟨w.2.trans (single_eq G c.α Q h),w.2⟩

end GraphRegularity.Occ
