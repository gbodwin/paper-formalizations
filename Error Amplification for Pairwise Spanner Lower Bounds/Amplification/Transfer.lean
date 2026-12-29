import Amplification.Arms
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section
variable {k D : ℕ} {V : Type} {G : SimpleGraph V} {hk : 0 < k}
  {H : SimpleGraph (V × Arm k D)}

def restrict (H : SimpleGraph (V × Arm k D)) (hk : 0 < k) (d : Fin D) :=
  SimpleGraph.comap (point hk d) H

lemma subgraph (sub : H ≤ graph G hk D) (d : Fin D) : restrict H hk d ≤ G := by
  intro x y e
  have e' : (graph G hk D).Adj (point hk d x) (point hk d y) := sub e
  have hn : x ≠ y := fun h => e'.ne (congrArg _ h)
  rcases ((fromRel_adj ..).mp e').2 with (⟨_,_,_,a⟩|a)|(⟨_,_,_,a⟩|a)
  · exact a
  · exact (hn a.1).elim
  · exact a.symm
  · exact (hn (Eq.symm a.1)).elim

def Cost (G : SimpleGraph V) (x y : V) (fee n : ℕ) :=
  ∃ p : G.Walk x y, p.length + fee ≤ n

lemma charge {x y : V} {fee fee' n : ℕ} (h : Cost G x y fee n)
    (hf : fee' ≤ fee + 1) : Cost G x y fee' (n+1) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,by omega⟩

lemma horizontal {x y z : V} {fee n : ℕ} (e : G.Adj x y) (h : Cost G y z fee n) :
    Cost G x z fee (n+1) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.cons e,by rw [Walk.length_cons]; omega⟩

lemma step_cases {a b : V × Arm k D} (e : (graph G hk D).Adj a b) (d : Fin D) :
    (a.1 = b.1 ∧ height a.2 ≤ height b.2 + 1 ∧ potential d a.2 ≤ potential d b.2 + 1) ∨
    ∃ j : Fin D, a.2 = root hk j ∧ b.2 = root hk j ∧ G.Adj a.1 b.1 := by
  rcases ((fromRel_adj ..).mp e).2 with (h|⟨h,he⟩)|(⟨j,ha,hb,h⟩|⟨h,he⟩)
  · exact Or.inr h
  · left
    rw [← he]
    refine ⟨h,?_,(lip d a.2).2⟩
    rcases vertical a.2 with ⟨_,eq⟩|eq <;> rw [eq] <;> omega
  · exact Or.inr ⟨j,hb,ha,h.symm⟩
  · left
    rw [← he]
    refine ⟨h.symm,?_,(lip d b.2).1⟩
    rcases vertical b.2 with ⟨_,eq⟩|eq <;> rw [eq]; omega

lemma accounting (sub : H ≤ graph G hk D) (d : Fin D) {x : V} {a z : V × Arm k D}
    (p : H.Walk a z) (hz : z = point hk d x) :
    Cost G a.1 x (potential d a.2) p.length ∧
    (Cost (restrict H hk d) a.1 x (height a.2) p.length ∨
      Cost G a.1 x (height a.2 + 2*k) p.length) := by
  induction p with
  | nil =>
    subst_vars
    exact ⟨⟨.nil,by simp [point,potential,root]⟩,.inl ⟨.nil,le_rfl⟩⟩
  | @cons a b z e p ih =>
    obtain ⟨h,alt⟩ := ih hz
    rw [Walk.length_cons]
    rcases step_cases (sub e) d with ⟨he,hh,hp⟩|⟨j,ha,hb,he⟩
    · rw [he]
      exact ⟨charge h hp,alt.imp (fun q => charge q hh) (fun q => charge q (by omega))⟩
    rw [ha]
    rw [hb] at h alt
    refine ⟨horizontal he h,?_⟩
    by_cases hd : d = j
    · subst j
      have er : (restrict H hk d).Adj a.1 b.1 := by
        change H.Adj (a.1,root hk d) (b.1,root hk d)
        rw [show (a.1,root hk d) = a from Prod.ext rfl ha.symm,show (b.1,root hk d) = b from Prod.ext rfl hb.symm]
        exact e
      exact alt.imp (horizontal er) (horizontal he)
    · right
      simp [potential,root,hd] at h
      simpa [height,root] using horizontal he h

def LongSpans (G H : SimpleGraph V) (D b : ℕ) :=
  H ≤ G ∧ ∀ x y, ↑D ≤ G.edist x y → H.edist x y ≤ G.edist x y + ↑b

/-- Each private copy must span every finite base distance. -/
theorem transfer (h : LongSpans (graph G hk D) H D (2*k-1)) (d : Fin D)
    (P : Finset (V × V)) : Spans G (restrict H hk d) P (2*k-1) := by
  refine ⟨subgraph h.1 d,?_⟩
  rintro ⟨x,y⟩ _
  change (restrict H hk d).edist x y ≤ G.edist x y + _
  by_cases hr : G.Reachable x y
  · obtain ⟨w,hw⟩ := up hk d hr
    obtain ⟨w',hw'⟩ := w.reachable.exists_walk_length_eq_edist
    have h₁ := accounting (le_refl (graph G hk D)) d w'.reverse (x := x) rfl
    obtain ⟨p,hp⟩ := h₁.1
    rw [Walk.length_reverse] at hp
    change p.length + (k+D) ≤ w'.length at hp
    have hd : ↑D ≤ (graph G hk D).edist (point hk d x) (y,tip k D) := by
      rw [← hw',ENat.natCast_le_natCast]; omega
    have hb := (h.2 _ _ hd).trans (add_le_add_left (edist_le w) _)
    rw [← Nat.cast_add] at hb
    obtain ⟨v,hv⟩ := (edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hb)).exists_walk_length_eq_edist
    rw [← hv,ENat.natCast_le_natCast] at hb
    have h₂ := (accounting h.1 d v.reverse (x := x) rfl).2
    rw [Walk.length_reverse] at h₂
    change Cost (restrict H hk d) y x (k+D) v.length ∨ Cost G y x (k+D+2*k) v.length at h₂
    rcases h₂ with ⟨q,hq⟩|⟨q,hq⟩
    · rw [← hr.coe_dist_eq_edist,← Nat.cast_add]
      apply (edist_le q.reverse).trans
      rw [ENat.natCast_le_natCast,Walk.length_reverse]
      omega
    · have lo := dist_le q
      rw [dist_comm] at lo
      omega
  · simp [edist_eq_top_of_not_reachable hr]
end
end Amplification.Threshold
