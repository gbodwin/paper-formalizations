import VFTEmulators.FanRoles
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

open Role
def potential (p : ℕ) := (univ : Finset (Coin (N m p))).filter fun q =>
  ∀ e ∈ legs q, 0 < block J e ∧ block J e < 8
def okEdge (i j : N m p) := 0 < tag J i j ∧ tag J i j < 8
theorem potential2 (b c d : N m p) :
    (b,c,d,none) ∈ potential J p ↔ okEdge J b d ∧ okEdge J d c := by
  rw [potential,mem_filter];simp [legs,okEdge,show ∀ i j : N m p, block J s(i,j) = tag J i j from fun _ _ => rfl]
theorem potential3 (b c d e : N m p) :
    (b,c,d,some e) ∈ potential J p ↔ okEdge J b d ∧ okEdge J d e ∧ okEdge J e c := by
  rw [potential,mem_filter];simp [legs,okEdge,show ∀ i j : N m p, block J s(i,j) = tag J i j from fun _ _ => rfl]
theorem readDigit (b c : N m p) (e : okEdge J b c) : digit (role b) (role c) = tag J b c := by
  cases b <;> cases c <;> simp [okEdge,tag,role,digit] at e ⊢ <;> split at e <;> simp_all
theorem readAll (f : ℕ → Bool) {q : Coin (N m p)} (h : q ∈ potential J p) :
    graphTest f (shape q) = true ↔ ∀ e ∈ legs q, f (block J e) = true := by
  obtain ⟨b,c,d,_|e⟩ := q
  · obtain ⟨l,r⟩ := (potential2 J ..).mp h
    simp [graphTest,shape,legs,readDigit J _ _ l,readDigit J _ _ r,
      show ∀ i j : N m p, block J s(i,j) = tag J i j from fun _ _ => rfl]
  obtain ⟨l,k,r⟩ := (potential3 J ..).mp h
  simp [graphTest,shape,legs,readDigit J _ _ l,readDigit J _ _ k,readDigit J _ _ r,
    show ∀ i j : N m p, block J s(i,j) = tag J i j from fun _ _ => rfl]
theorem limits {q : Coin (N m p)} (h : q ∈ potential J p) :
    expo (shape q) ≤ 122 ∧ (bad (shape q) → expo (shape q) ≤ 82) ∧
    (xy (shape q) → expo (shape q) ≤ 85 ∧ ¬ early J q) := by
  have t := exhaustive (shape q)
  have ok : graphTest (0 < ·) (shape q) = true :=
    (readAll J _ h).mpr fun _ e => decide_eq_true ((mem_filter.mp h).2 _ e).1
  have e : graphTest (· < 6) (shape q) = true ↔ early J q := by
    rw [readAll J _ h];simp [early]
  simp [test,ok] at t
  rw [← e]
  grind
set_option maxHeartbeats 1800000 in
theorem safeChord (q : Coin (N m p)) (h : benign (role q.1) (role q.2.1) = true) : chord q := by
  obtain ⟨b,c,d,e⟩ := q
  intro A hb hc ok
  cases b <;> cases c <;> simp [benign,wide,role,link,legal,palette,allowed] at h hb hc ok ⊢ <;>
    split_ifs <;> simp_all
theorem XY {q : Coin (N m p)} {i j : Fin m} (e : link q = s(x i,y j)) :
    xy (shape q) = true := by
  rcases Sym2.eq_iff.mp e with ⟨g,h⟩|⟨g,h⟩ <;> simp [xy,shape,special,g,h,role]

end
end VFTEmulators.Gadget
