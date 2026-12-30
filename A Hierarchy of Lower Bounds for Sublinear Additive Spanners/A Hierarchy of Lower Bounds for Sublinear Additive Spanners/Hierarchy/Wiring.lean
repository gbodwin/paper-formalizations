import Hierarchy.Stage
set_option autoImplicit false
namespace Hierarchy.Product
noncomputable section
open Classical
variable {P Q V S X : Type} {d t r : ℕ}
variable (B : Block P Q V d t) (F : Track B.ask S X (r+1))

abbrev Wire (P X : Type) (r : ℕ) := Fin (r+1) × X × P
abbrev Node (P V X : Type) (r t : ℕ) :=
  Stage X V r ⊕ (Wire P X r × Fin (r*t+1))

def src (w : Wire P X r) := gate B r w.1 w.2.1 true w.2.2
def dst (w : Wire P X r) := gate B r (w.1.val+1) (F.next w.1 w.2.1 w.2.2) false w.2.2

def along (w : Wire P X r) (j : ℕ) : Node P V X r t :=
  if j = 0 then .inl (src B w)
  else if hj : j < r*t then .inr (w, ⟨j, by omega⟩)
  else .inl (dst B F w)

def height (z : Node P V X r t) :=
  match z with
  | .inl u => level B u
  | .inr (w,j) => level B (src B w) + j.val

def credit (q : S × Q) (z : Node P V X r t) :=
  match z with
  | .inl u => bonus B F q u
  | .inr (w,j) => ramp (bonus B F q (src B w)) (bonus B F q (dst B F w)) j

theorem span (w : Wire P X r) : level B (dst B F w) = level B (src B w) + r*t :=
  bridge_rise B w.1.isLt _ _ _

include F in
theorem height_bound (z : Node P V X r t) : height B z ≤ dist d t r := by
  rcases z with u|⟨w,j⟩
  · exact level_le _ _
  · have := level_le B (dst B F w)
    rw [span] at this
    change level B (src B w) + j.val ≤ _
    omega

theorem credit_bound (q : S × Q) (z : Node P V X r t) : credit B F q z ≤ r*t := by
  rcases z with u|⟨w,j⟩
  · exact bonus_le _ _ _ _
  · exact max_le (bonus_le _ _ _ _) ((Nat.sub_le _ _).trans (bonus_le _ _ _ _))

theorem height_along (w : Wire P X r) {j : ℕ} (hj : j ≤ r*t) :
    height B (along B F w j) = level B (src B w) + j := by
  unfold along
  split
  · subst j; rfl
  · split
    · rfl
    · rw [show j = r*t by omega]; exact span _ _ _

theorem credit_along (q : S × Q) (w : Wire P X r)
    (ok : F.valid w.1 w.2.1 w.2.2) (j : ℕ) :
    credit B F q (along B F w j) =
    ramp (bonus B F q (src B w)) (bonus B F q (dst B F w)) j := by
  unfold along
  split
  · subst j
    exact (max_eq_right (bridge_drop B F q w.1.isLt ok)).symm
  · split
    · rfl
    · have := bonus_le B F q (src B w)
      simp [credit, ramp, Nat.sub_eq_zero_of_le (show bonus B F q (src B w) ≤ j by omega)]

def insert (P : Type) (r t i : ℕ) (x : X) (v : V) : Node P V X r t :=
  .inl (index r i, x, some v)

def critical (q : S × Q) : Node P V X r t → Node P V X r t → Prop
  | .inl (i,x,some u), .inl (j,_,some v) =>
    i = j ∧ trace B F q i = x ∧ (B.orient i).mark q.2 u v
  | _, _ => False

theorem unique (p q : S × Q) (a b : Node P V X r t)
    (h : critical B F p a b) (g : critical B F q a b) : p = q := by
  unfold critical at h g
  split at h <;> try contradiction
  rename_i i x u j y v
  change i = j ∧ trace B F q i = x ∧ (B.orient i).mark q.2 u v at g
  have he := (B.orient i).exclusive _ _ _ _ h.2.2 g.2.2
  apply Prod.ext _ he
  have hh := h.2.1.trans g.2.1.symm
  unfold trace at hh
  rw [he] at hh
  exact F.start _ _ (by omega) hh

theorem clear (q : S × Q) (w : Wire P X r) {j : ℕ} (hj : j < r*t) :
    ¬critical B F q (along B F w j) (along B F w (j+1)) := by
  by_cases hz : j = 0
  · subst j
    by_cases h : 1 < r*t
    · simp [along, h, critical]
    · have hn : index r w.1 ≠ index r (w.1.val+1) := by
        intro he
        have := congrArg Fin.val he
        rw [index_val w.1.isLt.le, index_val w.1.isLt] at this; omega
      simp [along, h, src, dst, gate]
      split <;> split <;> simp [critical, hn]
  · simp [along, hz, hj, critical]

inductive edges : Node P V X r t → Node P V X r t → Prop where
  | inner {i : ℕ} (hi : live r i) (x : X) {a b : V} (e : (B.orient i).edge a b) :
    edges (insert P r t i x a) (insert P r t i x b)
  | bridge (w : Wire P X r) (ok : F.valid w.1 w.2.1 w.2.2) {j : ℕ} (hj : j < r*t) :
    edges (along B F w j) (along B F w (j+1))

theorem rises (a b : Node P V X r t) (e : edges B F a b) :
    height B b = height B a + 1 := by
  cases e with
  | @inner i hi x a b h =>
    have h' : i ≤ r+1 := by unfold live at hi; omega
    simp [height, insert, level, localVal, h', hi, (B.orient i).rises _ _ h, Nat.add_assoc]
  | bridge w _ hj =>
    rw [height_along B F w hj, height_along B F w hj.le, Nat.add_assoc]

theorem drops (q : S × Q) (a b : Node P V X r t) (e : edges B F a b)
    (m : ¬critical B F q a b) :
    credit B F q b ≤ credit B F q a ∧ credit B F q a ≤ credit B F q b + 1 := by
  cases e with
  | @inner i hi x a b h =>
    have h' : i ≤ r+1 := by unfold live at hi; omega
    by_cases hx : trace B F q i = x
    · have hn : ¬(B.orient i).mark q.2 a b := by
        simpa [critical, insert, h', hx] using m
      have hd := (B.orient i).drop _ _ _ h hn
      simp [credit, insert, bonus, localVal, h', hx, hi]
      omega
    · simp [credit, insert, bonus, h', hx]
  | bridge w ok hj =>
    rw [credit_along B F q w ok, credit_along B F q w ok]
    exact ramp_step _ _ _

end
end Hierarchy.Product
