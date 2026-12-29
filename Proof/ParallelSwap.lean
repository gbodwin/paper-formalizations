import LightEFTSpanners.NativeWeightedFaults
namespace LightEFTSpanners.NativeWeighted.Clip
open Finset
open scoped NNReal
variable {V E : Type*} {G : Graph V E} {w : E → ℝ≥0} {A B R S F D : Finset E}
variable {e d : E} {q : ℕ} [DecidableEq E]

def Copy (G : Graph V E) (w : E → ℝ≥0) (e d : E) : Prop :=
  w d ≤ w e ∧ ∀ u v, G.IsLink e u v → G.IsLink d u v

structure Spare (G : Graph V E) (w : E → ℝ≥0) (A : Finset E) (q : ℕ) (e : E) (D : Finset E) : Prop where
  sub : D ⊆ A.erase e
  count : q < D.card
  links : ∀ d ∈ D, Copy G w e d

theorem drop (h : Spare G w A q e D) : IsEFTSpanner G w A (A.erase e) q 1 := by
  apply edgewise_replacement _ _ _ _ _ _ (erase_subset _ _)
  intro F hF u v a l ha hf
  by_cases he : a = e
  · subst a
    obtain ⟨d,hd,hd'⟩ := not_subset.mp (show ¬ D ⊆ F from
      fun hs => h.count.not_ge ((card_le_card hs).trans hF))
    have hc := h.links d hd
    refine ⟨.cons d (hc.2 _ _ l) (h.sub hd) hd' (.nil v),?_⟩
    simpa [Walk.weight] using hc.1
  · exact ⟨.cons a l (mem_erase.mpr ⟨he,ha⟩) hf (.nil v),by simp [Walk.weight]⟩

omit [DecidableEq E] in
theorem reroute {F' : Finset E}
    (h : ∀ a ∈ A, a ∉ F → ∃ b ∈ B, b ∉ F' ∧ ∀ u v, G.IsLink a u v → G.IsLink b u v)
    {u v : G.vertexSet} (hp : Nonempty (Walk G A F u v)) : Nonempty (Walk G B F' u v) := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil u => exact ⟨.nil u⟩
  | cons a l ha hf p ih =>
    obtain ⟨b,hb,hb',hc⟩ := h a ha hf
    exact ⟨.cons b (hc _ _ l) hb hb' ih.some⟩

theorem swap (h : IsConnectivityPreserver G A R q) (hc : Copy G w e d)
    (hd : d ∈ A.erase e) (hn : d ∉ R) :
    IsConnectivityPreserver G (A.erase e) (insert d (R.erase e)) q := by
  refine ⟨insert_subset hd (erase_subset_erase _ h.1),?_⟩
  intro F hf u v hp
  by_cases hdf : d ∈ F
  · let T := insert e (F.erase d)
    have ht : T.card ≤ q := by
      have := card_insert_le e (F.erase d)
      have := card_erase_add_one hdf
      unfold T; omega
    have hin : Nonempty (Walk G A T u v) := by
      refine reroute ?_ hp
      intro a ha hfa
      exact ⟨a,(mem_erase.mp ha).2,by
        simp only [T,mem_insert,mem_erase]
        exact fun ha' => ha'.elim (mem_erase.mp ha).1 (fun p => hfa p.2),fun _ _ l => l⟩
    refine reroute ?_ (h.2 T ht u v hin)
    intro a ha hfa
    have had : a ≠ d := by rintro rfl; contradiction
    have hae : a ≠ e := by intro he; exact hfa (mem_insert.mpr (.inl he))
    exact ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨hae,ha⟩),
      fun haf => hfa (mem_insert_of_mem (mem_erase.mpr ⟨had,haf⟩)),fun _ _ l => l⟩
  · refine reroute ?_ (h.2 F hf u v ⟨hp.some.mono (erase_subset _ _)⟩)
    intro a ha hfa
    by_cases hae : a = e
    · subst a; exact ⟨d,mem_insert_self _ _,hdf,hc.2⟩
    · exact ⟨a,mem_insert_of_mem (mem_erase.mpr ⟨hae,ha⟩),hfa,fun _ _ l => l⟩

end LightEFTSpanners.NativeWeighted.Clip
