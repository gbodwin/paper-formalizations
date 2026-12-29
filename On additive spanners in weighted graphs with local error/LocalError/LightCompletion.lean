import LocalError.LightStep

namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {T I : Finset (Sym2 V)}
    {C β g α : ℝ} {L : ℕ}

theorem lightComplete (ht : N.Connected T) (hi : T ⊆ I) (hv : N.Valid I)
    (rich : N.Rich I (N.mass T g) (N.weight T) C β)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hb0 : 0 ≤ β) (hb : β ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α)) (P : Finset (V × V)) :
    ∃ K, N.Spans P K (4*β+4*α) ∧
      α*C*N.weight K ≤ α*C*N.weight I + 3*(∑ x, N.mass T g x)^2 * ((L:ℝ)+1) := by
  choose W hw stepper using lightStep ht hg hC hb0 hb ha ha' hL
  let μ := N.mass T g
  have hμ (x : V) : 0 ≤ μ x := hg.trans (N.mass_ge T g x)
  have aux (Q : Finset (V × V)) (H : Finset (Sym2 V)) (sub : I ⊆ H) (vh : N.Valid H)
      (w : ℝ) (hmin : ∀ z ∈ Q, w ≤ W z) :
      ∃ K, H ⊆ K ∧ N.Spans Q K (4*β+4*α) ∧
        α*C*N.weight K + 3*N.volume H μ L (2*α) w ≤
        α*C*N.weight H + 3*(∑ x, μ x)^2 * ((L:ℝ)+1) := by
    induction Q using Finset.strongInductionOn generalizing H w with
    | _ Q ih =>
      by_cases hp : Q.Nonempty
      · obtain ⟨z,hz,hm⟩ := exists_min_image Q W hp
        have entry : ∃ J, H ⊆ J ∧ N.Valid J ∧ N.Good J z (4*β+4*α) ∧
            α*C*N.weight J + 3*N.volume H μ L (2*α) (W z) ≤
            α*C*N.weight H + 3*N.volume J μ L (2*α) (W z) := by
          by_cases h : N.Good H z (4*β+4*α)
          · exact ⟨H,Subset.rfl,vh,h,le_rfl⟩
          exact stepper z H (hi.trans sub) vh (rich.mono sub) h
        obtain ⟨J,inc,vj,hg',hc⟩ := entry
        obtain ⟨K,hk,sp,cost⟩ := ih (Q.erase z) (erase_ssubset hz) J
          (sub.trans inc) vj (W z) (fun a h => hm a (mem_of_mem_erase h))
        refine ⟨K,inc.trans hk,⟨sp.1,?_⟩,?_⟩
        · intro a h
          by_cases he : a = z
          · subst a
            exact hg'.mono hk
          exact sp.2 a (mem_erase.mpr ⟨he,h⟩)
        have hmono := N.volume_mono (Subset.refl H) hμ L (show 0 ≤ 2*α by positivity) (hmin z hz)
        linarith
      · have heq := not_nonempty_iff_eq_empty.mp hp
        subst Q
        refine ⟨H,Subset.rfl,⟨vh,by simp⟩,?_⟩
        linarith [N.volume_bound H hμ L (2*α) w]
  obtain ⟨K,_,hs,hc⟩ := aux P I Subset.rfl hv 0 (fun z _ => hw z)
  refine ⟨K,hs,?_⟩
  change α*C*N.weight K ≤ α*C*N.weight I + 3*(∑ x, μ x)^2 * ((L:ℝ)+1)
  linarith [N.volume_nn I hμ L (2*α) 0]

end LocalError.Network
