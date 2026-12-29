import PublicGoods.AllDrops
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.AllDrops
def active (j : A) : Finset A := Finset.univ.erase j
def corner (j : A) : V := fun i => if i = j then 0 else 1
def heavy (j : A) : A := if j = 0 then 1 else 0
def light (j : A) : A := if j = 2 then 1 else 2
theorem heavy_mem (j : A) : heavy j ∈ active j := by fin_cases j <;> decide
theorem light_mem (j : A) : light j ∈ active j := by fin_cases j <;> decide
instance (j : A) : Nonempty (active j) := ⟨⟨heavy j,heavy_mem j⟩⟩

theorem top_values (j : A) :
    game.u (corner j) (heavy j) < game.u a (heavy j) ∧
    game.u a (light j) < game.u (corner j) (light j) := by
  fin_cases j <;> norm_num [baseline,game,u,common,total,penalty,bill,barrier,k,corner,heavy,light,a]

theorem missing {x : V} (hx : x ∈ Box) {j : A} (hz : x j = 0) (i : A) :
    game.u x i = (common x - 3*k i)/80 := by
  have hm : min (x 0) (min (x 1) (x 2)) ≤ x j := by fin_cases j <;> norm_num
  have hh : bill x i = 1 :=
    le_antisymm (bill_range hx i).2 ((show 1 ≤ barrier x by unfold barrier;linarith).trans
      (le_max_right _ _))
  change u _ _ = _
  rw [u,hh,mul_one]

theorem missing_strict {x y : V} (hx : x ∈ Box) (hy : y ∈ Box) (h : x < y)
    {j : A} (hz : y j = 0) (i : A) : game.u x i < game.u y i := by
  have he : x j = 0 := le_antisymm ((h.le j).trans hz.le) (hx.1 j)
  rw [missing hx he,missing hy hz]
  linarith [common_strict hx hy h]

theorem pad_top (j : A) : pad (active j) 1 = corner j := by
  ext i;by_cases h : i = j <;> simp [pad,active,corner,h]

theorem projected_strict (j : A) {x y : Vec (active j)} (hx : x ∈ Box) (hy : y ∈ Box)
    (h : x < y) (i : active j) :
    (game.project (active j)).u x i < (game.project (active j)).u y i := by
  have hp : pad (active j) x < pad (active j) y := by
    constructor
    · intro l;by_cases hl : l ∈ active j
      · simpa [pad,hl] using h.le ⟨l,hl⟩
      simp [pad,hl]
    intro hn
    exact h.not_ge fun l => by simpa using hn l.val
  exact missing_strict (pad_box _ hx) (pad_box _ hy) hp
    (pad_sup _ y j (by simp [active])) i.val

theorem projected_top (j : A) {x : Vec (active j)} (hx : x ∈ Box)
    (h : (game.project (active j)).WeakPareto x) : x = 1 := by
  by_contra hn
  exact h 1 ⟨zero_le_one,le_rfl⟩
    (projected_strict j hx ⟨zero_le_one,le_rfl⟩ (lt_of_le_of_ne hx.2 hn))

/-- Even after abandoning both the cap and the objective, no replacement
point can meet the stated sign and projected efficiency requirements. -/
theorem incompatible (j : A) (x : Vec (active j)) (hx : x ∈ Box)
    (h : (game.project (active j)).WeakPareto x) :
    (∃ i : active j, (game.project (active j)).u x i < game.u a i) ∧
    (∃ i : active j, game.u a i < (game.project (active j)).u x i) := by
  rw [projected_top j hx h]
  refine ⟨⟨⟨heavy j,heavy_mem j⟩,?_⟩,⟨⟨light j,light_mem j⟩,?_⟩⟩
  · change game.u (pad (active j) 1) (heavy j) < _
    rw [pad_top];exact (top_values j).1
  change _ < game.u (pad (active j) 1) (light j)
  rw [pad_top];exact (top_values j).2

theorem impossible (j : A) :
    ¬ ∃ x ∈ Box, (game.project (active j)).Pareto x ∧
      ((∀ i : active j, game.u a i < (game.project (active j)).u x i) ∨
        (game.project (active j)).u x ≤ restrict (active j) (game.u a)) := by
  rintro ⟨x,hx,hp,hs⟩
  obtain ⟨⟨i,hi⟩,⟨l,hl⟩⟩ := incompatible j x hx hp.weak
  exact hs.elim (fun h => (h i).not_ge hi.le) fun h => hl.not_ge (h l)

theorem unique_pair (j : A) (c t : Vec (active j)) (hc : c ∈ Box)
    {x : Vec (active j)} (ho : (game.project (active j)).Opt c t x) : x = c := by
  by_contra h
  apply (show (game.project (active j)).gain t c ≤ (game.project (active j)).gain t x
    from ho.2 (show c ∈ Icc 0 c from ⟨hc.1,le_refl c⟩)).not_gt
  apply Economy.gain_lt.mpr
  intro i
  exact ((game.project (active j)).gain_le t x i).trans_lt (sub_lt_sub_right
    (projected_strict j (ho.box hc) hc (lt_of_le_of_ne ho.1.2 h) i) _)

theorem capped_fails (j : A) {x : Vec (active j)}
    (ho : (game.project (active j)).Opt (restrict (active j) a)
      (restrict (active j) (game.u a)) x) :
    x = restrict (active j) a ∧
    (∀ i : active j, (game.project (active j)).u x i < game.u a i) ∧
    ¬ (game.project (active j)).WeakPareto x := by
  have he := unique_pair j _ _ (restrict_box _ inside.box) ho
  refine ⟨he,?_,fun h => ?_⟩
  · intro i
    rw [he]
    have hb := restrict_box (active j) inside.box
    have hl := pad_le (active j) inside.box.1 (b := restrict (active j) a) ⟨hb.1,le_refl _⟩
    have hn : pad (active j) (restrict (active j) a) ≠ a := by
      intro h
      have hz := pad_sup (active j) (restrict (active j) a) j (by simp [active])
      rw [h] at hz;exact (inside j).1.ne' hz
    exact game.ext (pad_box _ hb) inside.box (lt_of_le_of_ne hl.2 hn) i.val (by simp [restrict])
  have htop := projected_top j (ho.box (restrict_box _ inside.box)) h
  let i : active j := ⟨heavy j,heavy_mem j⟩
  exact (inside i.val).2.ne (congrFun (he.symm.trans htop) i)
end PublicGoods.AllDrops
