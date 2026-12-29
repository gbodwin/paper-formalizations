import SubsetFT.Grid
namespace SubsetFT.Transfer
open Rect
variable {n k : Nat}

namespace Hard
open Label
variable {F : Hard n k} {i j h l : Fin k}

abbrev reduced (n k : Nat) (H : Rel (codec n k).nodes.length) := (codec n k).pull H base
variable {H : Rel (codec n k).nodes.length}
def safe (F : Hard n k) (i j : Fin k) (a m : Nat) :=
  a ≤ m ∧ (F.fail i j < a → F.limit i j + a < m + last k)

def via (F : Hard n k) (H : Rel (codec n k).nodes.length) (i j : Fin k) (v : Fin n) (m : Nat) :=
  F.limit i j < m ∨ ∃ r : Fin k, r.val ≤ i.val ∧ ∃ b,
    Walk (reduced n k H) (unit n) (F.s r) v b ∧ price r + 2 + b ≤ m

def state (F : Hard n k) (H : Rel (codec n k).nodes.length) (i j : Fin k) :
    Label n k → Nat → Prop
  | .base v, m => F.via H i j v m
  | .line a, m => F.safe i j a m
  | .left r a, m => ∃ d, F.safe i j (start r) d ∧ m = d+1+a
  | .right r a, m => ∃ d, F.via H i j (F.t r) d ∧ m = d+1+a

theorem step {a b : Label n k} {m : Nat} (sub : Sub H F.net)
    (no : ¬ Within (reduced n k H) (unit n) (F.s i) (F.t j) (F.d i j))
    (e : F.Arc a b) (edge : H (key a) (key b))
    (ne : a ≠ line (F.fail i j)) (_ : b ≠ line (F.fail i j))
    (hyp : F.state H i j a m) : F.state H i j b (m+1) := by
  cases e with
  | lineStep z =>
    have miss : z ≠ F.fail i j := fun eq => ne (by rw [eq])
    change F.safe i j z m at hyp
    change F.safe i j (z+1) (m+1)
    unfold safe at *
    omega
  | take r => exact ⟨m,hyp,rfl⟩
  | along r z =>
    obtain ⟨d,h,rfl⟩ := hyp
    exact ⟨d,h,rfl⟩
  | enter r =>
    obtain ⟨d,h,rfl⟩ := hyp
    have eq := addL r
    have le := h.1
    by_cases ri : r.val ≤ i.val
    · exact Or.inr ⟨r,ri,0,.nil,by omega⟩
    have later := F.order (Nat.lt_of_not_ge ri) j
    have high := h.2 (by unfold fail;unfold out at later;omega)
    have len : last k ≤ price r := Nat.le_add_right _ _
    exact Or.inl (by omega)
  | old h =>
    rcases hyp with high|⟨r,ri,d,q,le⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨r,ri,_,.step q edge,by unfold unit;omega⟩
  | leave r => exact ⟨m,hyp,rfl⟩
  | back r z =>
    obtain ⟨d,h,rfl⟩ := hyp
    exact ⟨d,h,rfl⟩
  | land h l =>
    obtain ⟨d,w,rfl⟩ := hyp
    have bound := F.last_le h l
    have len : F.out h l ≤ F.R h l := by unfold R;omega
    refine And.intro (by omega) ?_
    intro late
    apply Nat.lt_of_not_ge
    intro le
    rcases w with bad|⟨r,ri,z,q,lo⟩
    · omega
    have incl : Sub (reduced n k H) F.G := by
      intro a b e
      have e' := (sub e).2.2
      rw [Code.inverse (base_in _),Code.inverse (base_in _)] at e'
      cases e' with | old a => exact a
    obtain ⟨rfl,rfl,rfl,k⟩ := F.identify ri late ((F.opt r l).2 (q.mono incl)) (by omega)
    exact no ⟨_,q,k⟩

theorem recover (sub : Sub H F.net)
    (q : Within (cut H (.vertex (key (line (F.fail i j))))) (unit _)
      (source n k) (target n k) (F.limit i j)) :
    Within (reduced n k H) (unit n) (F.s i) (F.t j) (F.d i j) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,w,k⟩ := q
  have endState : F.safe i j (last _) d :=
    Code.invariant (line_in (Nat.zero_le _)) (line_in (Nat.le_refl _)) sub (F.state H i j)
      (And.intro (Nat.le_refl _) (fun h => False.elim (Nat.not_lt_zero _ h)))
      (fun _ _ _ => step sub no) w
  have := F.last_le i j
  unfold out at this
  have := endState.2 (by unfold fail;omega)
  omega
end Hard
end SubsetFT.Transfer
