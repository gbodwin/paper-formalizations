import OffUpper
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

variable {G F' : V → V → Prop} {r q : P} {x y z : V} {m l : Nat}
inductive Travel (G : V → V → Prop) : V → V → Nat → Prop
| nil (x : V) : Travel G x x 0
| step {x y z : V} {m : Nat} : G x y → Travel G y z m → Travel G x z (m+1)

theorem Travel.join (a : Travel G x y m) (b : Travel G y z l) : Travel G x z (m+l) := by
  induction a with
  | nil => simpa using b
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih b)

theorem Travel.lift (a : Travel G x y m) (b : ∀ ⦃i j⦄, G i j → F' i j) :
    Travel F' x y m := by
  induction a with
  | nil => exact .nil _
  | step e _ ih => exact .step (b e) ih

def jumps (E : Edge P V) (x y : V) := ∃ q, E q x y

theorem noReturn (d : Data E s ps vs) (u : Absolute E)
    {f : V → Nat} (up : ∀ ⦃q i j⦄, E q i j → f i < f j)
    (i : inc s r x) (b : Travel (jumps E) y z m)
    (j : inc s r z) (p' : Prior E (· ≠ ·) r x y) (lt : f x < f y) : False := by
  induction b with
  | nil =>
    rcases d.sys.total i j (fun eq => Nat.ne_of_lt lt (congrArg f eq)) with h|h
    · exact u h p'
    exact Nat.lt_asymm lt (up h)
  | step e _ ih =>
    obtain ⟨q,h⟩ := e
    by_cases eq : q=r
    · subst q
      rcases d.sys.total i (d.sys.support h).1 (fun a => Nat.ne_of_lt lt (congrArg f a)) with a|a
      · exact u a p'
      exact Nat.lt_asymm lt (up a)
    exact ih j (.step p' eq h) (Nat.lt_trans lt (up h))

/-- First step of any route through the row closures with both endpoints on r. -/
theorem canonical (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (i : inc s r x) (j : inc s r z) (h : E q x y) (b : Travel (jumps E) y z m) :
    q=r := by
  obtain ⟨f,up⟩ := g
  exact Classical.byContradiction (fun ne => noReturn d u up i b j (.step .same ne h) (up h))

theorem follow (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (i : inc s r x) (j : inc s r z) (b : Travel (jumps E) x z m) : Travel (E r) x z m := by
  induction b with
  | nil => exact .nil _
  | step e w ih =>
    obtain ⟨q,h⟩ := e
    have eq := canonical d u g i j h w
    subst q
    exact .step h (ih (d.sys.support h).2 j)

theorem fixed (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (i : inc s r x) (j : inc s r z) (b : Travel (unionNet E) x z m) :
    Travel (NextEdge E r) x z m ∧ ix E s r z = ix E s r x + m := by
  induction b with
  | nil => exact ⟨.nil _,rfl⟩
  | step e w ih =>
    obtain ⟨q,h⟩ := e
    have eq := canonical d u g i j h.1 (w.lift (fun _ _ a => by
      obtain ⟨t,b⟩ := a
      exact ⟨t,b.1⟩))
    subst q
    obtain ⟨k',e'⟩ := ih (d.sys.support h.1).2 j
    exact ⟨.step h k',by rw [e',Hop.unit d h];omega⟩

theorem uniqueNext (d : Data E s ps vs) (e : NextEdge E r x y) (h : NextEdge E r x z) : y=z := by
  apply Classical.byContradiction
  intro ne
  rcases d.sys.total (d.sys.support e.1).2 (d.sys.support h.1).2 ne with b|b
  · exact h.2 ⟨_,e.1,b⟩
  exact e.2 ⟨_,h.1,b⟩

theorem segment (d : Data E s ps vs) (e : E r x y) :
    ∃ m, Travel (unionNet E) x y m := by
  obtain ⟨m,_,_,f,h,j,t⟩ := d.connect (n:=ix E s r y) e (by omega)
  have a : ∀ l, l≤m → Travel (unionNet E) x (f l) l := by
    intro l
    induction l with
    | zero => rw [h];exact fun _ => .nil _
    | succ l ih =>
      intro b
      exact (ih (by omega)).join (.step (t _ b) (.nil _))
  exact ⟨m,j ▸ a m (Nat.le_refl _)⟩

/-- Data and order pass to an arbitrary thinning, including independently
chosen subsequences of rows in the oracle argument. -/
theorem thinning (d : Data E s ps vs) (u : Absolute E) (g : DAG E) (K : P → V → Prop) :
    Data (restrict E K) (retained s K) ps vs ∧ Absolute (restrict E K) ∧ DAG (restrict E K) := by
  obtain ⟨f,up⟩ := g
  refine ⟨d.filtered _,?_,f,fun _ _ _ h => up h.1⟩
  intro r i j h w
  apply u h.1
  clear h
  induction w with
  | same => exact .same
  | step _ ne b ih => exact .step ih ne b.1

theorem fixedThroughSplits {f : Q → P} {g : W → V} {B : Q → Q → Prop}
    (dag : DAG E) (ref : Refinement E A F B f g) : DAG F := by
  obtain ⟨a,t⟩ := dag
  exact ⟨a ∘ g,fun _ _ _ h => t (ref.maps h)⟩
end Bridge.Clean.Offline
