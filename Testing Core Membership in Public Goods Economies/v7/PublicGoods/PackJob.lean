import PublicGoods.PriceWidth
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy
variable {n : ℕ}

def objective (n : ℕ) : Row n := ⟨0,fun _ => -1⟩

def packJob (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) : Job n :=
  unitJob [objective n] ++ hardJob (residualRows ids w x ++ caps ids 1)

theorem free_mass {ids : List (Fin n)} {y : RV n} (hy : Free ids y) :
    mass y = mass (restrict ids.toFinset y) := by
  have e : ∑ i ∈ ids.toFinset, y i = ∑ i, y i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy i (fun h => hi (List.mem_toFinset.mpr h))
  exact e.symm.trans (Finset.sum_subtype ids.toFinset (p := fun i => i ∈ ids.toFinset)
    (fun _ => Iff.rfl) y)

theorem pack_eq (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (y : RV n) (z : ℝ) :
    Primal (packJob ids w x) y z ↔
      feasibleRows ids (residualRows ids w x) y ∧ z ≤ -mass y := by
  have he : (objective n).eval y = -mass y := by simp [objective,Row.eval,mass]
  have hf : Holds [objective n] y z ↔ z ≤ -mass y := by simp [Holds,he]
  have ht : feasibleQ (1 : QV n) := fun i => ⟨zero_le_one,le_rfl⟩
  rw [packJob,mixed_iff,hf]
  have hc : Holds (residualRows ids w x ++ caps ids 1) y 0 ↔
      Holds (residualRows ids w x) y 0 ∧ Holds (caps ids 1) y 0 := List.forall_mem_append
  rw [hc]
  constructor
  · rintro ⟨hb,hz,hr,h⟩
    exact ⟨⟨hb,((caps_iff ids _ ht y hb).mp h).2,hr⟩,hz⟩
  rintro ⟨⟨hb,h,hf'⟩,hz⟩
  exact ⟨hb,hz,hf',(caps_iff ids _ ht y hb).mpr
    ⟨by simpa [liftQ,show liftQ (1 : QV n) = 1 by ext; simp [liftQ]] using hb.2,h⟩⟩

theorem pack_legal (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x) :
    Legal (packJob ids w x) := by
  have hz := lp_zero (restrict_box ids.toFinset ((feasible_iff _).mp hx)).1 (price ids.toFinset w)
  exact ⟨⟨_,_,(pack_eq _ _ _ _ _).mpr ⟨unpack_rows _ _ _ hx _ hz,le_rfl⟩⟩,
    ⟨(1,objective n),by simp [packJob,unitJob],rfl⟩⟩

def toPack {ids : List (Fin n)} {w : MatrixQ n} {x : QV n}
    (u : Ticket (packJob ids w x)) : ℚ × QV n := (-u.z,u.x)

theorem pack_reply (ids : List (Fin n)) (w : MatrixQ n) (x : QV n) (hx : feasibleQ x)
    (u : Ticket (packJob ids w x)) (h : Verify _ u) :
    acceptable ids w x (toPack (ids:=ids) (w:=w) (x:=x) u) := by
  let S := ids.toFinset
  let a := restrict S (liftQ x)
  obtain ⟨hb,hu⟩ := (pack_eq _ _ _ _ _).mp (verified_primal h)
  obtain ⟨hf,hv⟩ := (residual_iff _ _ _ hx _).mp hb
  have he : (u.z : ℝ) = -mass (liftQ u.x) :=
    le_antisymm hu (optimal h ((pack_eq _ _ _ _ _).mpr ⟨hb,le_rfl⟩))
  refine ⟨⟨a - restrict S (liftQ u.x),hv,?_⟩,?_⟩
  · unfold packed liftPack toPack
    dsimp only
    rw [sub_sub_cancel,Rat.cast_neg,he,neg_neg,free_mass hf]
    exact Prod.ext rfl (pad_restrict S (fun i hi => hf i (fun e => hi (List.mem_toFinset.mpr e))))
  rintro _ ⟨v,hv',rfl⟩
  have hp := unpack_rows ids w x hx v hv'
  have hm := optimal h ((pack_eq _ _ _ _ _).mpr ⟨hp,le_rfl⟩)
  rw [free_mass hp.2.1] at hm
  have er (y : Vec ids.toFinset) : restrict ids.toFinset (pad ids.toFinset y) = y :=
    funext fun i => pad_val _ _ i
  rw [er] at hm
  change ((-u.z:ℚ):ℝ) ≤ mass (a-v)
  rw [Rat.cast_neg]
  exact neg_le.mp hm
end PublicGoods.Exact.Bits
