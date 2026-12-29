import VertexModel
namespace LightEFTSpanners.VertexLower
open SimpleGraph Finset LightSpanners
variable {m f : ℕ} {F : Finset (Site m f)}

theorem adjacent_layers {x y : Site m f} (hx : x ∉ F) (hy : y ∉ F)
    (hxy : layer x ≤ layer y+1) (hyx : layer y ≤ layer x+1) :
    (surviving (band m f) F).Reachable x y := by
  by_cases h : x=y
  · subst y; exact Reachable.rfl
  · exact Adj.reachable (show (surviving (band m f) F).Adj x y from
      ⟨⟨h,Or.inl ⟨hxy,hyx⟩⟩,hx,hy⟩)

theorem interval {x y : Site m f} (hx : x ∉ F) (hy : y ∉ F) (hxy : layer x ≤ layer y)
    (h : ∀ j : Fin (2*m+2), layer x < j.val → j.val < layer y →
      ∃ u : Site m f, u ∉ F ∧ u.1 = j) :
    (surviving (band m f) F).Reachable x y := by
  induction eqn : layer y using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases hclose : layer y ≤ layer x+1
    · exact adjacent_layers hx hy (by omega) hclose
    let j : Fin (2*m+2) := ⟨n-1,by unfold layer at eqn;omega⟩
    obtain ⟨a,ha,ha'⟩ := h j (by dsimp [j];omega) (by dsimp [j];omega)
    have hpos : layer a = n-1 := by simp [layer,ha',j]
    have hreach := ih (n-1) (by omega) ha (by omega) (fun l h₁ h₂ => h l h₁ (by omega)) hpos
    exact hreach.trans (adjacent_layers ha hy (by omega) (by omega))

theorem chord_route (z : Fin f) (i : Fin m) (hf : F.card < 2*f)
    (hl : left z i ∉ F) (hr : right z i ∉ F) :
    (surviving (band m f) F).Reachable (left z i) (right z i) := by
  let mid : Fin (2*m+2) := ⟨2*i.val+1,by omega⟩
  by_cases hs : cloud f mid ⊆ F
  · obtain ⟨a,ha,h₀⟩ := spare hf mid hs ⟨0,by omega⟩ (by simp [mid])
    obtain ⟨b,hb,h₁⟩ := spare hf mid hs ⟨2*m+1,by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp [mid] at this; omega)
    have hA : layer a = 0 := by simp [layer,h₀]
    have hB : layer b = 2*m+1 := by simp [layer,h₁]
    have hab : a ≠ b := by intro h; subst b;omega
    have wrap : (surviving (band m f) F).Adj a b :=
      ⟨⟨hab,Or.inr (Or.inl ⟨hA,hB⟩)⟩,ha,hb⟩
    have hL := interval ha hl (by omega) (fun j _ hj => spare hf mid hs j (by
      rintro rfl; dsimp [layer,left,mid] at hj; omega))
    have hR := interval hr hb (by dsimp [layer,right] at *;omega) (fun j hj _ =>
      spare hf mid hs j (by rintro rfl;dsimp [layer,right,mid] at hj;omega))
    exact hL.symm.trans (wrap.reachable.trans hR.symm)
  · obtain ⟨a,ha,haf⟩ := not_subset.mp hs
    have eq : layer a = 2*i.val+1 := by rw [layer,mem_cloud.mp ha]
    exact (adjacent_layers hl haf (by dsimp [layer,left] at *;omega) (by dsimp [layer,left] at *;omega)).trans
      (adjacent_layers haf hr (by dsimp [layer,right] at *;omega) (by dsimp [layer,right] at *;omega))

theorem band_preserves (m : ℕ) (z : Fin f) {q : ℕ} (hq : q < 2*f) :
    Preserves (input m z) (band m f) q := by
  refine ⟨fun _ _ h => Or.inl h,?_⟩
  intro F hF x y
  refine ⟨MultigraphCuts.reachable_of_edge_routes (surviving (input m z) F) (surviving (band m f) F) ?_,fun h =>
    h.mono (show surviving (band m f) F ≤ surviving (input m z) F from fun _ _ h' => ⟨Or.inl h'.1,h'.2⟩)⟩
  intro a b hab
  obtain ⟨h,ha,hb⟩ := hab
  rcases h with h|⟨i,hi⟩
  · exact Adj.reachable (show (surviving (band m f) F).Adj a b from ⟨h,ha,hb⟩)
  · rw [chord,Sym2.eq_iff] at hi
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact chord_route z i (hF.trans_lt hq) ha hb
    · exact (chord_route z i (hF.trans_lt hq) hb ha).symm

end LightEFTSpanners.VertexLower
