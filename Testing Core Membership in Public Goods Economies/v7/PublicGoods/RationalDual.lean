import PublicGoods.GridMargin
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy
variable {n k : ℕ}

def pricesQ (D : Data n k) (ids : List (Fin n)) (x : QV n) :=
  dualQ (grid D ids x)

def priceCheck (D : Data n k) (ids : List (Fin n)) (x : QV n) (w : MatrixQ n) :=
  (eliminate (List.finRange (n*n)) (grid D ids x)).any fun r =>
    decide (r.row.bias ≤ 0 ∧ ∀ i j, w i j = r.tag i j)

theorem grid_tracked (D : Data n k) (hd : Valid D) (ids : List (Fin n)) (x : QV n)
    (hf : Free ids (liftQ x)) (t : RV (n*n)) :
    ∀ r ∈ grid D ids x, Tracked ids.toFinset (gameMargin D hd ids.toFinset x t) t r := by
  rw [grid_all]
  have a (i j : ids.toFinset) : Monotone (price ids.toFinset (atom i j)) ∧
      price ids.toFinset (atom i j) 1 = 1 := by
    refine ⟨fun Y Z h => ?_, by rw [atom_apply]; rfl⟩
    rw [atom_apply,atom_apply]
    exact h i j
  constructor
  · intro i l
    refine ⟨(a i i).1,(a i i).2,?_⟩
    rw [diag_eval]
    change price ids.toFinset (atom i i) _ ≤ _
    rw [atom_apply,diag_margin _ _ _ _ hf]
    exact sub_le_sub (pay_le _ _ _ _) le_rfl
  intro i j he
  refine ⟨(a i j).1,(a i j).2,?_⟩
  change price ids.toFinset (atom i j) _ ≤ _
  rw [atom_apply,cross_margin _ _ _ _ _ _ _ he]

theorem priceCheck_sound (D : Data n k) (hd : Valid D) (ids : List (Fin n))
    (x : QV n) (hx : feasibleQ x) (hf : Free ids (liftQ x)) (w : MatrixQ n)
    (hw : priceCheck D ids x w = true) :
    ((economy D hd).project ids.toFinset).Multiplier (restrict ids.toFinset (liftQ x))
      (price ids.toFinset w) 0 := by
  obtain ⟨r,hr,hp⟩ := List.any_eq_true.mp hw
  obtain ⟨hb,he⟩ := of_decide_eq_true hp
  have eq : w = r.tag := funext fun i => funext (he i)
  subst w
  have b (t : RV (n*n)) (ht : t ∈ Box) := tracked_end (List.finRange (n*n)) ht
    (fun i hi => False.elim (hi (List.mem_finRange i))) (grid_tracked D hd ids x hf t) r hr
  have b0 := b 0 zero_box
  refine ⟨b0.1,b0.2.1,fun Y hY => ?_⟩
  obtain ⟨t,ht,rfl⟩ := grid_surj _ _ hx _ hY
  exact (b t ht).2.2.trans
    (by simpa [Row.eval] using (Rat.cast_nonpos.mpr hb : (r.row.bias : ℝ) ≤ 0))

theorem pricesQ_checked (D : Data n k) (hd : Valid D) (ids : List (Fin n))
    (x : QV n) (hx : feasibleQ x) (hf : Free ids (liftQ x))
    (hn : ∀ y ∈ Set.Icc 0 (restrict ids.toFinset (liftQ x)), ¬ ∀ i,
      ((economy D hd).project ids.toFinset).u (restrict ids.toFinset (liftQ x)) i <
      ((economy D hd).project ids.toFinset).u y i) :
    priceCheck D ids x (pricesQ D ids x) = true := by
  let rs := grid D ids x
  have he : ¬∀ r ∈ eliminate (List.finRange (n*n)) rs, 0 < r.row.bias := by
    intro hh
    obtain ⟨t,ht,z,hz,hr⟩ := eliminate_positive _ _ hh
    have hle := (grid_iff D hd ids x hf _ _).mp hr
    exact no_margin (restrict_box _ ((feasible_iff _).mp hx)) hn
      ⟨_,fromGrid_box _ x hx _ ht,fun i j => (Rat.cast_pos.mpr hz).trans_le (hle i j)⟩
  obtain ⟨r,hr,hb,eq⟩ := pick_spec _ he
  have heq : pricesQ D ids x = r.tag := eq
  rw [heq]
  exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true ⟨hb,fun _ _ => rfl⟩⟩
end PublicGoods.Exact
