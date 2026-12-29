prelude
import Oracle55
namespace Appendix55
open JointCover
abbrev Edge := Nat × Nat
def e : Edge := (0,1)
def l : Edge := (0,2)
def r : Edge := (2,1)
def graph := [e,l,r]
def jobs : Plan Edge Edge := [(e,[e]),(e,[l,r])]
def self (p : Plan Edge Edge) := ∃ j ∈ p, j.1=e ∧ e ∈ j.2

theorem feasible : Routes id id [e] graph 2 2 1 jobs ∧ (∀ j ∈ jobs, j.1=e) := by
  refine ⟨⟨?_,?_,?_⟩,by simp [jobs]⟩
  · intro j h
    rcases List.mem_cons.mp h with h|h
    · subst j; exact ⟨.step e,by decide,by simp [graph]⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨.join (.step l) (.step r),by decide,by simp [graph]⟩
  · simp [jobs,mass,hit]
  · intro a
    have hl : ([e,l,r] : List Edge).Nodup := by decide
    exact Fabric.oneHit hl a

theorem forced {p : Plan Edge Edge} {R : Nat} (ok : Routes id id [e] graph 2 R 1 p)
    (only : ∀ j ∈ p, j.1=e) : self p := by
  apply Classical.byContradiction
  intro no
  have bad : Routes id id [e] [l,r] 2 R 1 p := by
    refine ⟨fun j m => ⟨(ok.1 _ m).1,(ok.1 _ m).2.1,?_⟩,ok.2⟩
    intro a h
    exact (List.mem_cons.mp ((ok.1 _ m).2.2 _ h)).resolve_left
      (fun q => no ⟨j,m,only j m,q ▸ h⟩)
  have n := cut_bound (cut:=[l]) (side:=fun v => decide (v=0)) bad (by decide)
    (by simp [e,crosses])
    (by simp [crosses,l,r])
  exact absurd n (by decide)

theorem survives : AtMost id (avoid graph [e]) 2 e :=
  ⟨[l,r],.join (.step l) (.step r),by decide,by simp [avoid,graph,e,l,r]⟩
end Appendix55
