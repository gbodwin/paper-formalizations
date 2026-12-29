import InputTape

/- The DFS-to-components argument separates the local event invariants
from the global identification of the strongly connected components. -/
namespace ShortcutRAM.Components
variable {V : Type} {G D : V → V → Prop} {s t u : V} {xs : List V}

/-- Discovery/finish times are enter/retire events, including those for
singleton vertices. Unseen isolates may be placed after the incident events. -/
structure Forest (G : V → V → Prop) where
  enterAt : V → Nat
  leaveAt : V → Nat
  leave_unique : ∀ x y, leaveAt x = leaveAt y → x=y
  ordered : ∀ x, enterAt x < leaveAt x
  scanned : ∀ x y, G x y → enterAt y < leaveAt x
  stack : ∀ x y, enterAt x ≤ enterAt y → enterAt y < leaveAt x →
    Reaches G x y ∧ (x = y ∨ leaveAt y < leaveAt x)

/-- A transpose tree reaches its root in the original direction. Its root
was selected by maximum remaining finish time. Scans from an earlier tree
cannot leave an incoming neighbor for a later tree. -/
structure ReverseForest (p : Forest G) where
  root : V → V
  upTo : ∀ x, Reaches G x (root x)
  maximum : ∀ x, p.leaveAt x ≤ p.leaveAt (root x)
  earlier : ∀ x y, G x y → p.leaveAt (root y) ≤ p.leaveAt (root x)

theorem Forest.discovered {p : Forest G} (r : ReverseForest p)
    (w : Walk G s t xs) (peak : p.leaveAt (r.root s) ≤ p.leaveAt t) :
    p.enterAt t ≤ p.enterAt s := by
  induction w with
  | stop => exact Nat.le_refl _
  | @step a b z tail e _ ih =>
    have lt := p.scanned _ _ e
    have hi := ih (Nat.le_trans (r.earlier _ _ e) peak)
    have bound := Nat.le_trans (r.maximum a) peak
    by_cases h : p.enterAt z ≤ p.enterAt a
    · exact h
    have inv := (p.stack a z (by omega) (by omega)).2
    rcases inv with rfl | gt
    · exact Nat.le_refl _
    omega

theorem ReverseForest.down {p : Forest G} (r : ReverseForest p) (x : V) :
    Reaches G (r.root x) x := by
  obtain ⟨xs,w⟩ := r.upTo x
  exact (p.stack _ _ (Forest.discovered r w (Nat.le_refl _))
    (Nat.lt_of_lt_of_le (p.ordered x) (r.maximum x))).1

theorem ReverseForest.descend {p : Forest G} (r : ReverseForest p)
    (h : Reaches G s t) : p.leaveAt (r.root t) ≤ p.leaveAt (r.root s) := by
  obtain ⟨_,w⟩ := h
  induction w with
  | stop => exact Nat.le_refl _
  | step e _ ih => exact Nat.le_trans ih (r.earlier _ _ e)

theorem ReverseForest.classify {p : Forest G} (r : ReverseForest p) (x y : V) :
    r.root x = r.root y ↔ Same G x y := by
  constructor
  · intro e
    exact ⟨(r.upTo x).trans (e.symm ▸ r.down y),(r.upTo y).trans (e ▸ r.down x)⟩
  intro h
  exact p.leave_unique _ _ (Nat.le_antisymm (r.descend h.2) (r.descend h.1))

structure OutputLines {p : Forest G} (r : ReverseForest p) (D : V → V → Prop) where
  last : V → V
  pos : V → Nat
  ends : ∀ s, r.root s = r.root (last s)
  ordered : ∀ s, ∃ xs, Walk D (r.root s) (last s) xs ∧
    ∀ v, r.root v = r.root s → v ∈ xs ∨ v = last s
  bridge : ∀ s t, G s t → r.root s ≠ r.root t → D (last s) (r.root t)
  emitted : ∀ a b, D a b → (r.root a = r.root b ∧ pos a < pos b) ∨
    ∃ s t, G s t ∧ r.root s ≠ r.root t ∧ a = last s ∧ b = r.root t

def OutputLines.lines {p : Forest G} {r : ReverseForest p} (d : OutputLines r D) : Lines G D :=
  ⟨r.root,d.last,d.pos,r.classify,fun x => ⟨r.down x,r.upTo x⟩,
    fun x => (r.classify _ _).mp (d.ends x),d.ordered,d.bridge,d.emitted⟩

theorem OutputLines.valid {p : Forest G} {r : ReverseForest p} (d : OutputLines r D) :
    (∀ s t, Reaches D s t → Reaches D t s → s=t) ∧
    ∀ n ell cs, IsCover D n ell cs → IsCover G n ell cs :=
  ⟨fun _ _ => d.lines.acyclic,fun _ _ _ => d.lines.transport⟩

end ShortcutRAM.Components
