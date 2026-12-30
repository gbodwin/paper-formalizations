import WingMark
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {X Y Z : Type} {s : List X} {l : List Y} {r : List Z} {d : Nat}
  {f : X → Y} {g : X → Z} {hit : X → List X → Prop}

/-- Opponents can ban whole classes of *either* key, paying once per class. -/
def Rich (hit : X → List X → Prop) (f : X → Y) (g : X → Z) (l : List Y) (r : List Z)
    (d : Nat) (s : List X) (x : X) :=
  ∀ a : List Y, ∀ b : List Z, f x∉a → g x∉b → a ⊆ l → b ⊆ r →
    a.length≤d → b.length≤d →
    ∃ t, List.Sublist t s ∧ hit x t ∧ ∀ z∈t, f z∉a ∧ g z∉b

theorem avoidBoth (pd : 0<d) (left : ∀ x∈s, f x∈l) (right : ∀ x∈s, g x∈r)
    (poor : ∀ x∈s, ¬ Rich hit f g l r d s x) :
    ∃ t, List.Sublist t s ∧ s.length≤16*d*d*t.length ∧
      ∀ x∈t, ¬ hit x t := by
  classical
  have bad : ∀ x, ∃ a : List Y, ∃ b : List Z, x∈s →
      f x∉a ∧ g x∉b ∧ a ⊆ l ∧ b ⊆ r ∧ a.length≤d ∧ b.length≤d ∧
      ∀ t, List.Sublist t s → (∀ z∈t, f z∉a ∧ g z∉b) → ¬ hit x t := by
    intro x
    by_cases hx : x∈s
    · apply Classical.byContradiction
      intro no
      apply poor x hx
      intro a b i j c e u v
      apply Classical.byContradiction
      exact fun h => no ⟨a,b,fun _ => ⟨i,j,c,e,u,v,fun t m y z => h ⟨t,m,z,y⟩⟩⟩
    exact ⟨[],[],fun m => False.elim (hx m)⟩
  let a := fun x => Classical.choose (bad x)
  let b := fun x => Classical.choose (Classical.choose_spec (bad x))
  have info := fun x m => Classical.choose_spec (Classical.choose_spec (bad x)) m
  obtain ⟨u,us,i,j⟩ := oneKey f a (by omega : 0<2*d)
    (fun x m => ⟨left x m,(info x m).1,(info x m).2.2.1,
      Nat.mul_le_mul_left 2 (info x m).2.2.2.2.1⟩)
  obtain ⟨t,tu,c,e⟩ := oneKey g b (by omega : 0<2*d)
    (fun x m => ⟨right x (us.subset m),(info x (us.subset m)).2.1,
      (info x (us.subset m)).2.2.2.1,Nat.mul_le_mul_left 2 (info x (us.subset m)).2.2.2.2.2.1⟩)
  have ts := tu.trans us
  refine ⟨t,ts,?_,fun x m => (info x (ts.subset m)).2.2.2.2.2.2 t ts
    (fun z h => ⟨j x (tu.subset m) z (tu.subset h),e x m z h⟩)⟩
  apply Nat.le_trans i
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*d) c))
  exact Nat.le_of_eq (by rw [show 16=2*2*2*2 by decide];ac_rfl)

theorem pruneBad (pd : 0<d) (left : ∀ x∈s, f x∈l) (right : ∀ x∈s, g x∈r)
    (hit : X → List X → Prop) :
    ∃ t, List.Sublist t s ∧ count s (fun x => ¬Rich hit f g l r d s x)≤16*d*d*t.length ∧
      ∀ x∈t, ¬ hit x t := by
  let u := select s (fun x => ¬Rich hit f g l r d s x)
  have us : u.Sublist s := sub
  obtain ⟨t,tu,a,b⟩ := avoidBoth (hit:=hit) pd
    (fun x m => left x (us.subset m)) (fun x m => right x (us.subset m))
    (fun x m h => (sel.mp m).2 (fun l r i j c e p q => by
      obtain ⟨w,v,y,z⟩ := h l r i j c e p q
      exact ⟨w,v.trans us,y,z⟩))
  exact ⟨t,tu.trans us,a,b⟩
end Bridge.Clean.Wing
