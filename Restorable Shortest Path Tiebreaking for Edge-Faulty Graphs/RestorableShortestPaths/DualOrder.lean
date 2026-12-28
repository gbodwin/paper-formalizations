import RestorableShortestPaths.DualAssemble

/-! Normalize two edge failures against the actual selected walks.
Repeated and oppositely presented edges may leave only one effective failure. -/
namespace RestorableShortestPaths.InternalFaults
variable {V : Type*} [Fintype V] {G : Graph V} {S : Finset V} {ρ : Family V}
  {s t : V} {A : Finset V} {F : Route V} {a b : Arc V}

omit [Fintype V] in
theorem Serves.mono (h : Serves G A s t F) {B : Finset V} (sub : A ⊆ B) :
    Serves G B s t F := by
  intro hr hn
  obtain ⟨p,x,hp,he,hx⟩ := h hr hn
  exact ⟨p,x,hp,he,sub hx⟩

theorem selected (hs : s ∈ S) (sub : preds G ρ 1 S t ⊆ A) {R : Route V}
    (hv : Valid G R) (hl : R.length ≤ 1) (hj : Reach (G.without R) s t)
    (hn : s ≠ t) (hp : Shortest (G.without F) s t (ρ R s t)) :
    ∃ q x, Shortest (G.without F) s t q ∧ Ends q x t ∧ x ∈ A := by
  obtain ⟨x,p,eq,_⟩ := Preferred.last_arc hp (fun he => hn (Walk.nil_eq
    (he ▸ hp.walk : Walk (G.without F) s t [])))
  exact ⟨_,x,hp,⟨p,eq⟩,sub (mem_preds.mpr ⟨s,hs,R,hv,hl,hj,p,eq⟩)⟩

omit [Fintype V] in
theorem pair_comm (G : Graph V) (a b : Arc V) :
    G.without [a,b] = G.without [b,a] := by
  ext x y
  simp only [Graph.without_adj,List.forall_mem_cons]
  tauto

omit [Fintype V] in
theorem orient {p : Route V} (G : Graph V) (h : ¬ Avoids p a) :
    ∃ e ∈ p, G.delete a = G.delete e := by
  rcases not_avoids.mp h with ha|ha
  · exact ⟨a,ha,rfl⟩
  · exact ⟨_,ha,(G.delete_swap a).symm⟩

theorem ordered (hr : RPTS G 1 ρ) (hs : s ∈ S) (sub : preds G ρ 1 S t ⊆ A)
    (both : ∀ e ∈ ρ [] s t, ∀ f ∈ ρ [e] s t, Serves G A s t [e,f])
    (ha : ¬ Avoids (ρ [] s t) a) (b : Arc V) : Serves G A s t [a,b] := by
  obtain ⟨e,he,eq⟩ := orient G ha
  have hπ := hr [] (by simp [Valid]) (by simp)
  have hj : Reach G s t := by
    by_contra h
    simp [hπ.miss h] at he
  have hv : Valid G [e] := Valid.cons (by simp [Valid]) ((hπ.hit hj).walk.mem_adj he)
  have hF : G.without [a,b] = (G.without [e]).delete b := by
    rw [pair_comm]; simp [eq]
  unfold Serves
  rw [hF]
  intro hj' hn
  have hu : Reach (G.without [e]) s t := hj'.mono (fun h => h.1)
  by_cases hb : Avoids (ρ [e] s t) b
  · exact selected (F:=[b,e]) hs sub hv (by simp) hu hn
      (((hr [e] hv (by simp)).hit hu).delete hb)
  obtain ⟨f,hf,eq'⟩ := orient (G.without [e]) hb
  have ho := both e he f hf
  unfold Serves at ho
  rw [pair_comm] at ho
  rw [eq'] at hj' ⊢
  exact ho hj' hn

theorem all_lists (hr : RPTS G 1 ρ) (hs : s ∈ S) (sub : preds G ρ 1 S t ⊆ A)
    (both : ∀ e ∈ ρ [] s t, ∀ f ∈ ρ [e] s t, Serves G A s t [e,f])
    (hv : Valid G F) (hl : F.length ≤ 2) : Serves G A s t F := by
  by_cases small : F.length ≤ 1
  · exact fun hj hn => selected hs sub hv small hj hn ((hr F hv small).hit hj)
  obtain ⟨a,b,rfl⟩ : ∃ a b, F=[a,b] := by
    match F with
    | [] | [_] => simp at small
    | [a,b] => exact ⟨a,b,rfl⟩
    | _::_::_::_ => simp at hl
  by_cases ha : Avoids (ρ [] s t) a
  · by_cases hb : Avoids (ρ [] s t) b
    · intro hj hn
      have hj' := hj.mono (G.without_sub [a,b])
      have empty : Valid G [] := by simp [Valid]
      exact selected hs sub empty (by simp) hj' hn
        ((((hr [] empty (by simp)).hit hj').delete hb).delete ha)
    · have h := ordered hr hs sub both hb a
      unfold Serves at h ⊢
      rwa [pair_comm]
  · exact ordered hr hs sub both ha b

end RestorableShortestPaths.InternalFaults
