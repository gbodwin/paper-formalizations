import VertexRoutes
import VertexCost
namespace LightEFTSpanners.VertexLower
open SimpleGraph Finset LightSpanners
variable {m f q : ℕ}

def middle (i : Fin m) : Fin (2*m+2) := ⟨2*i.val+1,by omega⟩
noncomputable def height (i : Fin m) (x : Site m f) : ℝ := if layer x ≤ 2*i.val then 0 else 5

theorem forced {H : SimpleGraph (Site m f)} (z : Fin f)
    (h : VFT (input m z) H (price m f) 4 f) (i : Fin m) : chord z i ∈ H.edgeSet := by
  by_contra hn
  let F := cloud f (middle i)
  have he : (surviving (input m z) F).Adj (left z i) (right z i) := by
    refine ⟨Or.inr ⟨i,rfl⟩,?_,?_⟩
    · intro hx; have := congrArg Fin.val (mem_cloud.mp hx); dsimp [left,middle] at this; omega
    · intro hx; have := congrArg Fin.val (mem_cloud.mp hx); dsimp [right,middle] at this; omega
  obtain ⟨p,hp⟩ := (h.2 F (by simp [F])).2 _ _ he.toWalk
  have hw : walkWeight (price m f) p ≤ 4*(price m f (chord z i)) := by
    simpa [chord,SimpleGraph.Adj.toWalk,walkWeight] using hp
  rw [price_chord] at hw
  have hh : height i (right z i)-height i (left z i) ≤ walkWeight (price m f) p := by
    apply potential_le_walkWeight (height i)
    intro a b hab
    obtain ⟨hadj,ha,hb⟩ := hab
    have hnot (x : Site m f) (hx : x ∉ F) : layer x ≠ 2*i.val+1 :=
      fun h' => hx (mem_cloud.mpr (Fin.ext h'))
    have h₁ := hnot a ha
    have h₂ := hnot b hb
    have pos := price_pos s(a,b)
    unfold height
    split_ifs with bleft aleft aleft
    all_goals try linarith
    rcases h.1 hadj with hband|⟨j,hj⟩
    · have ha0 : layer a = 0 := by have := hband.2; omega
      have hbmax : layer b = 2*m+1 := by have := hband.2; omega
      rw [price,ite_eq_left (wrap_of ha0 hbmax)]
      norm_num
    · have hji : j=i := by
        have heq := hj
        rw [chord,Sym2.eq_iff] at heq
        rcases heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [layer,left,right] at bleft aleft <;> omega
      subst j
      exact False.elim (hn (hj ▸ (mem_edgeSet H).mpr hadj))
  simp [height,layer,right,left] at hh
  norm_num at hw
  exact (by norm_num : ¬ (5:ℝ) ≤ 4) (hh.trans hw)

theorem ratio {H R : SimpleGraph (Site m f)} (z : Fin f) (hm : 0 < m) (hq : q < 2*f)
    (h : VFT (input m z) H (price m f) 4 f) (hr : Optimal (input m z) R (price m f) q) :
    (m:ℝ)/(1+5*(f:ℝ)^2) ≤ competitiveLightness H R (price m f) := by
  let i : Fin m := ⟨0,hm⟩
  have he : (input m z).Adj (left z i) (right z i) := Or.inr ⟨i,rfl⟩
  have hpos := optimal_pos hr price_pos he
  have hupper := (hr.2 _ (band_preserves m z hq)).trans (cost_upper m f)
  exact (div_le_div_iff₀ (by positivity) hpos).mpr
    (mul_le_mul (cost_lower z (forced z h)) hupper hpos.le (by
      exact le_trans (by positivity) (cost_lower z (forced z h))))

end LightEFTSpanners.VertexLower
