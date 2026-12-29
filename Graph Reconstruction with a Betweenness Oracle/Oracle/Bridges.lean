import Oracle.Rates

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r u v a b : V} {T : V → V → Prop}

/-- Definition 4, retaining both orientations of the surviving edges. -/
def SPG (G : SimpleGraph V) (r : V) (X : Finset V) (u v : V) :=
  u ∈ X ∧ v ∈ X ∧ G.Adj u v ∧ G.dist r u ≠ G.dist r v

theorem depth_from_spg {v : V} (S : Star G r X) (R : Star H r X)
    (e : SPG G r X = SPG H r X) (h : v ∈ X) : H.dist r v ≤ G.dist r v := by
  by_cases n : v = r
  · simp [n]
  obtain ⟨a,ha,⟨g,d⟩,_⟩ := S.parent h n
  have z : SPG G r X a v := ⟨ha,h,g,by omega⟩
  rw [e] at z
  have := dist_eq_one_iff_adj.mpr z.2.2.1
  have := (R.reach ha).dist_triangle_left v
  have := depth_from_spg S R e ha
  omega
termination_by G.dist r v
decreasing_by omega

theorem along_spg {a : V} (S : Star G r X) (R : Star H r X)
    (e : SPG G r X = SPG H r X) (h : v ∈ X) (p : Bet G r a v) : Bet H r a v := by
  by_cases n : a = v
  · subst a; exact Bet.last (R.reach h)
  obtain ⟨b,g,t⟩ := first p.2.1 n
  obtain ⟨rb,ra⟩ := p.insert t
  have ha := S.closed h p
  have hb := S.closed h rb
  have lt := ra.strict g.ne
  have edge : SPG G r X a b := ⟨ha,hb,g,lt.ne⟩
  rw [e] at edge
  have := depth_from_spg S R e ha
  have := depth_from_spg R S e.symm hb
  have a' := ((upward R ha (by omega : H.dist r a < H.dist r b)).mp edge.2.2.1).1
  exact (a'.join (along_spg S R e h rb)).1
termination_by G.dist a v
decreasing_by have := t.2.2; have := dist_eq_one_iff_adj.mpr g; omega

theorem same_iff_spg (S : Star G r X) (R : Star H r X) :
    Same G H r X ↔ SPG G r X = SPG H r X := by
  constructor
  · intro w
    funext a b
    by_cases ha : a ∈ X
    · by_cases hb : b ∈ X
      · rcases lt_trichotomy (G.dist r a) (G.dist r b) with l|l|l
        · simp [SPG,ha,hb,← w.layer ha,← w.layer hb,w.up ha hb l]
        · simp [SPG,← w.layer ha,← w.layer hb,l]
        · have eq := (G.adj_comm a b).trans ((w.up hb ha l).trans (H.adj_comm b a))
          simp [SPG,ha,hb,← w.layer ha,← w.layer hb,eq]
      · simp [SPG,hb]
    · simp [SPG,ha]
  · exact fun e => ⟨S,R,fun _ _ _ h => ⟨along_spg S R e h,along_spg R S e.symm h⟩⟩

/-- Witness paths in the original graph following exactly the chosen arcs. -/
inductive Follows (T : V → V → Prop) : {u v : V} → G.Walk u v → Prop
  | nil (u : V) : Follows T (Walk.nil (u := u))
  | cons {u a v : V} {e : G.Adj u a} {q : G.Walk a v} :
    T u a → Follows T q → Follows T (.cons e q)

theorem Follows.extend {p : G.Walk r u} (h : Follows T p) (e : G.Adj u v) (t : T u v) :
    Follows T (p.append (.cons e .nil)) := by
  induction h with
  | nil => exact .cons t (.nil _)
  | cons g _ ih => exact .cons g (ih e t)

theorem Spanning.path {v : V} (t : Spanning G r X T) (h : v ∈ X) :
    ∃ p : G.Walk r v, Follows T p ∧ p.IsPath ∧ p.length = G.dist r v := by
  by_cases n : v = r
  · subst v; exact ⟨.nil,.nil _,by simp,by simp⟩
  obtain ⟨u,e,_⟩ := t.total h n
  obtain ⟨hu,_,g,l⟩ := t.arc e
  obtain ⟨p,f,_,d⟩ := Spanning.path t hu
  have len : (p.append (.cons g .nil)).length = G.dist r v := by simp [d,l]
  exact ⟨_,f.extend g e,Walk.isPath_of_length_eq_dist _ len,len⟩
termination_by G.dist r v
decreasing_by omega

theorem Spanning.acyclic (t : Spanning G r X T) (h : Relation.TransGen T a b) :
    G.dist r a < G.dist r b := by
  induction h with
  | single e => have := (t.arc e).2.2.2; omega
  | tail _ e ih => have := (t.arc e).2.2.2; omega

end
end Oracle
