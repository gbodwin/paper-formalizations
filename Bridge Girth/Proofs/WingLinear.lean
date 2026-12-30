import WingContact
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {P V Y : Type} {u : Rows P V} {ps : List P} {vs : List V}
  {E : Edge P V} {A : P → P → Prop} {n p T k d : Nat} {o : Bool}
  {f : P × V → Y} {l : List Y}

/-- For one keyed obstruction, only one marking pass is needed. -/
theorem oneCharge (sys : Data E u ps vs) (mo : Mode o A) (pos : 0<T)
    (cap : Caps u ps vs n p T) (pd : 0<d) (left : ∀ x∈u, f x∈l)
    (wide : T≤16*u.length)
    (b : P × V → List Y)
    (fits : ∀ x∈u, f x∉b x ∧ b x ⊆ l)
    (pay : 32*count u (fun x => d<(b x).length)≤T)
    (block : ∀ t, List.Sublist t u → (∀ x∈t, ∀ z∈t, f z∉b x) → legal E A k t) :
    Clean o n p k T (128*d) := by
  let v := select u (fun x => ¬ d<(b x).length)
  have vu : v.Sublist u := sub
  have low : T≤32*v.length := by
    have := part u (fun x => d<(b x).length)
    unfold v;unfold count at *;omega
  obtain ⟨t,tv,a,c⟩ := oneKey f b (by omega : 0<2*d)
    (fun x m => ⟨left x (vu.subset m),(fits x (vu.subset m)).1,(fits x (vu.subset m)).2,
      Nat.mul_le_mul_left 2 (Nat.le_of_not_gt (sel.mp m).2)⟩)
  have tu := tv.trans vu
  apply clean sys mo cap.1 cap.2.1 (by omega) pos cap.2.2.1 cap.2.2.2.1
    cap.2.2.2.2 tu _ (block t tu c)
  rw [Nat.mul_assoc 128]
  rw [Nat.mul_assoc 2] at a
  omega

end Bridge.Clean.Wing
