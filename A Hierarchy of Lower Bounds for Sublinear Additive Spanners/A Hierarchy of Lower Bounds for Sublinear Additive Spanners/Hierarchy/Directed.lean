import Hierarchy.Clock
set_option autoImplicit false
namespace Hierarchy.Shortcut
variable {b L : ℕ} {P S X : Type}
variable (hb : 0 < b) (F : Frame P S X L)

abbrev Request (S P : Type) (b : ℕ) := Fin b → S × (Bool → P)
abbrev Vertex (X : Type) (b L : ℕ) := Fin (L+1) × (Fin b → X)

def position (q : Request S P b) (i : ℕ) (j : Fin b) : X :=
  F.pos (q j).1 (q j).2 (ticks j i)

def onPath (q : Request S P b) (v : Vertex X b L) := v.2 = position F q v.1
def score (q : Request S P b) (v : Vertex X b L) (j : Fin b) :=
  F.score (q j).1 (q j).2 (ticks j v.1) (v.2 j)

def move (v : Vertex X b L) (a : P) (j : Fin b) : X :=
  if phase hb v.1 = j then F.next (ticks j v.1) (v.2 j) a else v.2 j

def allowed (v : Vertex X b L) (a : P) :=
  let j := phase hb v.1
  F.valid (ticks j v.1) (v.2 j) a

def edge (u v : Vertex X b L) :=
  v.1.val = u.1.val+1 ∧ ∃ a, allowed hb F u a ∧ v.2 = move hb F u a

def track (q : Request S P b) (i : ℕ) : Vertex X b L :=
  (⟨min i L, by omega⟩, position F q i)

theorem designated (q : Request S P b) {i : ℕ} (hi : i ≤ L) :
    onPath F q (track F q i) := by simp [onPath, track, min_eq_left hi]

theorem zero_score {q : Request S P b} {v : Vertex X b L} (h : onPath F q v) (j : Fin b) :
    score F q v j = 0 := by
  unfold score
  rw [h]
  exact F.zero _ _ _ ((ticks_le j v.1).trans (by omega))

include hb in
theorem chain (q : Request S P b) :
    Walk (edge hb F) (track F q 0) (track F q L) L := by
  apply walk_line
  intro i hi
  unfold edge
  simp only [track, min_eq_left hi.le, min_eq_left (show i+1 ≤ L from hi)]
  let a := phase hb i
  have hok := F.follows (q a).1 (q a).2 (ticks a i) ((ticks_le a i).trans_lt hi)
  refine ⟨trivial, _, hok.1, ?_⟩
  funext j
  by_cases e : phase hb i = j
  · subst j
    simp only [position, tick_step hb, move, ↓reduceIte]
    exact hok.2.symm
  · simp [position, tick_step hb, move, e]

theorem location_unique {q q' : Request S P b} {u v : Vertex X b L}
    (large : u.1.val + 2*b ≤ v.1.val)
    (a : onPath F q u) (a' : onPath F q' u) (e : onPath F q v) (e' : onPath F q' v) :
    q = q' := by
  funext j
  have hu := congrFun (a.symm.trans a') j
  have hv := congrFun (e.symm.trans e') j
  have h := rigidity F (twice j large) ((ticks_le j v.1).trans (by omega)) hu hv
  exact Prod.ext h.1 h.2

structure Good (q : Request S P b) (u v : Vertex X b L) : Prop where
  down : ∀ j, score F q v j ≤ score F q u j
  tight : (∀ j, score F q v j = score F q u j) → onPath F q u → onPath F q v

theorem Good.trans {q : Request S P b} {u v w : Vertex X b L}
    (a : Good F q u v) (e : Good F q v w) : Good F q u w := by
  refine ⟨fun j => (e.down j).trans (a.down j), ?_⟩
  intro h hu
  have m : ∀ j, score F q v j = score F q u j := fun j =>
    le_antisymm (a.down j) ((h j) ▸ e.down j)
  exact e.tight (fun j => (h j).trans (m j).symm) (a.tight m hu)

theorem step_good (q : Request S P b) {u v : Vertex X b L} (h : edge hb F u v) :
    Good F q u v := by
  obtain ⟨hl,a,ok,hm⟩ := h
  have helper (j : Fin b) :
      score F q v j ≤ score F q u j ∧ (score F q v j = score F q u j →
        onPath F q u → v.2 j = position F q v.1 j) := by
    by_cases hj : phase hb u.1 = j
    · subst j
      let c := phase hb u.1
      have ht := (ticks_le c u.1).trans_lt (show u.1.val < L by omega)
      have g := F.compare (q c).1 (q c).2 _ (u.2 c) a ht ok
      simp only [score, hl, hm, position, tick_step hb, move, ↓reduceIte]
      rcases g with l|⟨e,_,eq⟩
      · exact ⟨l.le,fun e => (l.ne e).elim⟩
      · exact ⟨e.le,fun _ hu => eq.mpr (congrFun hu c)⟩
    · simp only [score, hl, hm, position, tick_step hb, move, hj, ↓reduceIte, Nat.add_zero]
      exact ⟨le_rfl,fun _ hu => congrFun hu j⟩
  exact ⟨fun j => (helper j).1, fun e hu => funext fun j => (helper j).2 (e j) hu⟩

theorem good_walk {R : Vertex X b L → Vertex X b L → Prop} (q : Request S P b)
    (h : ∀ x y, R x y → Good F q x y) {u v : Vertex X b L} {n : ℕ} (w : Walk R u v n) :
    Good F q u v := by
  induction w with
  | nil => exact ⟨fun _ => le_rfl,fun _ h => h⟩
  | step e => exact h _ _ e
  | join _ _ ih jh => exact Good.trans F ih jh

theorem rank {u v : Vertex X b L} {n : ℕ} (w : Walk (edge hb F) u v n) :
    v.1.val = u.1.val + n := by
  induction w with
  | nil => rfl
  | step e => exact e.1
  | join _ _ ih jh => omega

end Hierarchy.Shortcut
