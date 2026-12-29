import PublicGoods
set_option autoImplicit false
open Set
namespace PublicGoods.Verified
open AllDrops
theorem no_single_deletion :
    Inside a ∧ game.Core a ∧ game.Pareto a ∧
    (game.Opt a (game.u a) a ∧ ∀ y, game.Opt a (game.u a) y → y = a) ∧
    (∀ j : A, ¬ ∃ x ∈ Box, (game.project (active j)).Pareto x ∧
      ((∀ i : active j, game.u a i < (game.project (active j)).u x i) ∨
        (game.project (active j)).u x ≤ restrict (active j) (game.u a))) :=
  ⟨inside, stable, pareto, first, impossible⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι) (b t : Vec ι)
theorem attainable (hb : b ∈ Box) (ht : E.u b ≤ t) :
    ∃ x, E.Opt b t x ∧ (∀ y ∈ Icc 0 b, ¬ E.u x < E.u y) ∧
      ((∀ i, t i < E.u x i) ∨ E.u x ≤ t) ∧
      (E.Pareto x ↔ ∃ y, E.Opt b t y ∧ E.Pareto y) := by
  let x := Economy.select exactOracle E b t hb
  exact ⟨x.val,x.prop.1,x.prop.box_pareto hb,x.prop.sign hb ht,x.prop.full_iff hb⟩

theorem bounded (hb : b ∈ Box) :
    (∃ v r c, E.Protocol b v r c) ∧
    ∀ v r c, E.Protocol b v r c → (v = true ↔ E.Core b) ∧
      r ≤ Fintype.card ι ∧ (v = true → r = Fintype.card ι) ∧
      c ≤ 4*r + 1 ∧ c ≤ 4*Fintype.card ι + 1 :=
  ⟨Economy.protocol_exists exactOracle E hb,fun _ _ _ tr => tr.sound hb⟩
end PublicGoods.Verified
