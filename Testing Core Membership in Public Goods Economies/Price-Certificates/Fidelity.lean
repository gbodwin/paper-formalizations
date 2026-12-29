import PublicGoods
set_option autoImplicit false
open Set
namespace PublicGoods.Checked
open Economy Twin

theorem verify {ι : Type} [Fintype ι] [Nonempty ι]
    (O : Oracle) (E : Economy ι) {x : Vec ι} (hx : x ∈ Box)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    (∃ w, E.checkPrice O hx w = true) ∧
    (∀ w, E.checkPrice O hx w = true ↔ E.Multiplier x (asPrice w) 0) ∧
    (∀ w, E.checkPrice O hx w = true → asPrice w ∈ E.Prices x) :=
  ⟨checkPrice_exists O E hx hn,checkPrice_iff O E hx,fun w h =>
    multiplier_price ((checkPrice_iff O E hx w).mp h)⟩

/-- No finite value record can force even one valid answer, with both
primal solutions and the core verdict supplied as additional promises. -/
theorem no_sample_certificate (S : Finset V) :
    ¬ ∃ p, ∀ E : Economy A, Shared E → (∀ y ∈ S, base.u y = E.u y) → p ∈ E.Prices a := by
  rintro ⟨p,h⟩
  obtain ⟨E,he,hs,hd⟩ := obstruction.2 S
  exact hd p (h base obstruction.1 (fun _ _ => rfl)) (h E he hs)

/-- The answer to a fixed valid baseline certificate check is itself
undetermined by any finite set of utility samples. -/
theorem flip (O : Oracle) (w : Rows A) (h : base.checkPrice O a_box w = true)
    (S : Finset V) : ∃ E : Economy A, Shared E ∧ (∀ y ∈ S, base.u y = E.u y) ∧
      E.checkPrice O a_box w = false := by
  obtain ⟨E,he,hs,hd⟩ := obstruction.2 S
  refine ⟨E,he,hs,Bool.eq_false_iff.mpr fun ha => ?_⟩
  exact hd _ (multiplier_price ((checkPrice_iff O base a_box w).mp h))
    (multiplier_price ((checkPrice_iff O E a_box w).mp ha))

theorem nonvacuous (O : Oracle) : ∃ w, base.checkPrice O a_box w = true :=
  checkPrice_exists O base a_box fun y hy =>
    obstruction.1.1.weak y ⟨hy.1,hy.2.trans a_box.2⟩

end PublicGoods.Checked
