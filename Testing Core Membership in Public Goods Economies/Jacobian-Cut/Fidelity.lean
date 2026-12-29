import PublicGoods
set_option autoImplicit false
open Set
namespace PublicGoods.Direct
open Economy Junction

theorem jacobian_cut {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι)
    {x c t : Vec ι} {L : Jet ι} (hc : c ∈ Box) (ht : E.u c ≤ t)
    (ho : E.Opt c t x) (hg : E.gain t x ≤ 0) (hp : Positive x) (hd : E.HasJet x L) :
    Convex ℝ (jacSet x L) ∧
    (∃ v ∈ jacSet x L, IsMaxOn mass (jacSet x L) v) ∧
    ∀ v ∈ jacSet x L, IsMaxOn mass (jacSet x L) v →
      (∃ i, v i = x i) ∧ ∀ i, v i = x i → ∀ b, E.Possible c t b → b i = 0 := by
  have hx : x ∈ Box := ⟨ho.1.1,ho.1.2.trans hc.2⟩
  have hn := (lemma18 hc ht ho hg).2
  refine ⟨jac_convex x L,?_,fun v hv hm => ⟨jac_hits hd hx hp hn hv hm,?_⟩⟩
  · have he : jacSet x L = Icc 0 x ∩ ⋂ i, {v | 0 ≤ L i v} := by
      ext; simp [jacSet]
    have hcp : IsCompact (jacSet x L) := by
      rw [he]
      exact isCompact_Icc.inter_right (isClosed_iInter fun i =>
        isClosed_le continuous_const (L i).continuous)
    exact hcp.exists_isMaxOn ⟨0,⟨le_rfl,hx.1⟩,fun i => by simp⟩ mass_cont.continuousOn
  intro i hi b hb
  rw [← hd.ray_eq hx] at hv
  exact ray_safe hc ht ho hg hv hi hb

theorem obstruction :
    Inside a ∧ game.Pareto a ∧
    (∀ c, a ≤ c → ∀ y, game.Opt c (game.u a) y ↔ y = a) ∧
    ¬ Convex ℝ (game.raySet a ∩ {v | mass v = 1}) ∧
    game.du a (-mid) 0 = 9/400 ∧ (∀ v, 0 ≤ game.du a v → v = 0) :=
  ⟨inside,fun _ _ hu => hu.ne (congrArg game.u (unique hu.le).symm),first,
    nonconvex,by rw [du]; norm_num [M,A,B,C,mid,left,right],fun _ => upward⟩

end PublicGoods.Direct
