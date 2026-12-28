import RestorableShortestPaths.CoreSensitivity

/-!
# Projecting all short suffix queries past a large distance increase

As long as another deletion adds at most twice the radius, absorb it into
K. If the total increase exceeds this budget, some failures remain when
the loop stops. Each remaining edge adds more than twice the radius on its
own in G minus K. The sensitivity lemma and stability then imply that all
selected short suffixes already occur under the smaller fault budget.
-/

namespace RestorableShortestPaths.Distributed.Truncated

universe u
variable {V : Type u} {G : Graph V} {ρ : Family V} {s t : V}
    {R K F : Route V} {L f : Nat}

/-- A common choice of failures K preserves all surviving suffixes of
radius at most L ending at t. -/
def Lift (G : Graph V) (ρ : Family V) (t : V) (L : Nat) (F K : Route V) : Prop :=
  ∀ z q, Walk (G.without F) z t q → q.length ≤ L →
    Reach (G.without K) z t ∧ ρ K z t = ρ F z t

private theorem large_remaining (hr : RPTS G f ρ) (hs : Stable G f ρ)
    (hv : Valid G (R++K)) (hf : (R++K).length ≤ f) (hj : Reach (G.without (R++K)) s t)
    (hh : ∀ e ∈ R, (ρ K s t).length + 2*L < (ρ (e::K) s t).length) :
    Lift G ρ t L (R++K) K := by
  obtain ⟨hR,hK⟩ := valid_append.mp hv
  have hkl : K.length ≤ f := by rw [List.length_append] at hf; omega
  have hk := hr K hK hkl
  have hp := hk.hit (hj.mono (G.without_more R K))
  intro z q hw hl
  have hw' := hw.mono (G.without_more R K)
  have hz := hp.walk.append hw'.reverse
  refine ⟨hw'.reach,(hs.prepend hv hf (survives_more (hk.hit hw'.reach).walk ?_)).symm⟩
  intro e he
  have hsub : Subgraph (G.without (R++K)) ((G.without K).delete e) := remaining_sub G R K he
  have hlen : (e::K).length ≤ f := by
    have := List.length_pos_of_mem he
    rw [List.length_append] at hf
    rw [List.length_cons]
    omega
  have hq := (hr (e::K) (hK.cons (hR e he)) hlen).hit (hj.mono hsub)
  exact gap_avoid hp hq (hh e he) (hw.mono hsub) hl (hk.hit hz.reach) (hk.hit hw'.reach)

theorem gap_lift (hr : RPTS G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ)
    (m : Nat) (hm : R.length = m)
    (hv : Valid G (R++K)) (hf : (R++K).length ≤ f) (hj : Reach (G.without (R++K)) s t)
    (hg : (ρ K s t).length + 2*L*R.length < (ρ (R++K) s t).length) :
    ∃ A, Valid G A ∧ A.length < (R++K).length ∧ Lift G ρ t L (R++K) A := by
  induction m using Nat.strongRecOn generalizing R K with
  | ind m ih =>
    by_cases hh : ∀ e ∈ R, (ρ K s t).length + 2*L < (ρ (e::K) s t).length
    · have hn : R ≠ [] := by intro h; simp [h] at hg
      have hl := List.length_pos_iff.mpr hn
      exact ⟨K,(valid_append.mp hv).2,by rw [List.length_append]; omega,
        large_remaining hr hs hv hf hj hh⟩
    push Not at hh
    obtain ⟨e,he,hcheap⟩ := hh
    obtain ⟨B,C,rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨hR,hK⟩ := valid_append.mp hv
    obtain ⟨hB,hC⟩ := valid_append.mp hR
    have hv' := valid_append.mpr ⟨valid_append.mpr ⟨hB,hC.tail⟩,
      hK.cons (hC _ List.mem_cons_self)⟩
    have hlen : (B ++ e::C).length = (B++C).length + 1 := by simp [Nat.add_assoc]
    have hlen' : ((B ++ e::C) ++ K).length = ((B++C) ++ e :: K).length := by
      simp only [List.length_append,List.length_cons]
      omega
    have hf' := hlen' ▸ hf
    have heq := G.move_failure B C K (e := e) (a := e) (.inl rfl)
    have ht := hi _ _ hv hf hv' hf' heq
    rw [ht,hlen,Nat.mul_succ] at hg
    have hg' : (ρ (e::K) s t).length + 2*L*(B++C).length <
        (ρ ((B++C)++e::K) s t).length := by omega
    obtain ⟨A,hA,hl,hprop⟩ := ih (B++C).length (by omega) rfl hv' hf' (heq ▸ hj) hg'
    refine ⟨A,hA,by rwa [hlen'],?_⟩
    unfold Lift
    rw [heq,ht]
    exact hprop

theorem gap_lift_nil (hr : RPTS G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ)
    (hv : Valid G F) (hf : F.length ≤ f) (hj : Reach (G.without F) s t)
    (hg : (ρ [] s t).length + 2*L*F.length < (ρ F s t).length) :
    ∃ K, Valid G K ∧ K.length < F.length ∧ Lift G ρ t L F K := by
  simpa only [List.append_nil] using gap_lift hr hs hi (s := s) (t := t) (K := [])
    (R := F) (L := L) F.length rfl (by simpa using hv) (by simpa using hf)
    (by simpa using hj) (by simpa using hg)

end RestorableShortestPaths.Distributed.Truncated
