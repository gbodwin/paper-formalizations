import Spanning.LevelRecord

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

theorem group_grows {t : ℕ} {c : Vertex n} (u : chosen p t c = true) :
    group (start p t) c ⊆ group (start p (t+1)) c := by
  intro x hx
  exact mem_group.mpr (stayed p (mem_group.mp hx) u)

theorem previous {t : ℕ} {c v : Vertex n} (z : start p (t+1) v = some c) :
    ∃ w, start p t w = some c := by
  rcases (parent p z).2 with r|⟨w,r,_⟩
  · exact ⟨v,r⟩
  · exact ⟨w,r⟩

theorem growth {t : ℕ} {c v : Vertex n} (z : start p t v = some c) :
    Grew (saved p) t (group (start p t) c) := by
  induction t generalizing v with
  | zero =>
    have h : group (start p 0) c = {c} := by ext; simp [mem_group,start]
    rw [h]
    exact .seed c
  | succ t ih =>
    have ch := (parent p z).1
    have lt : t < p.rounds := by
      simp only [chosen,Bool.and_eq_true,decide_eq_true_eq] at ch
      omega
    obtain ⟨w,e⟩ := previous p z
    refine .extend (ih e) (group_grows p ch) ?_
    intro x hx old
    rcases (parent p (mem_group.mp hx)).2 with r|⟨y,r,j⟩
    · exact False.elim (old (mem_group.mpr r))
    · exact ⟨y,mem_group.mpr r,recorded_link p (.inl ⟨t,lt,j⟩)⟩

theorem cluster_valid {t : ℕ} {v : Vertex n} (a : t ≤ stop p v) :
    v ∈ cluster p t v ∧ Grew (saved p) t (cluster p t v) := by
  obtain ⟨c,e⟩ := (stage_iff p).mpr a
  rw [cluster_eq p e]
  exact ⟨mem_group.mpr e,growth p e⟩

end Spanning.Levels
