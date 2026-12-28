import RestorableShortestPaths.CoreWindowExchange

/-!
# Port validity and bounded auxiliary records

Although a non-published search state may be tentative, every parent it
names is incident to the processor. Only canonical labels are needed
when exchanging records. This supplies both hop and weight field bounds.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n f bits L B H j cap σ q : Nat} {s x y : Fin n} {e : Arc (Fin n)}
  {A : State n} {net : Inputs n} {S : Finset (Fin n)} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {π : Scheme (Fin n)}
  {a : Shift (addresses₁ n) q} {r : Record n}

theorem ExactRows.relay_port (h : ExactRows G ρ w S A)
    (hg : Generates G f w ρ) (hn : Incoming G w net) (hf : 1 ≤ f)
    (hw : FamilyFits G ρ w f bits)
    (hh : NoOverflow (singles A net bits L B) (L+B) cap a)
    (hy : (plan₁ A (run₁ A net bits L B cap a) s e L B H).parent x = some y) :
    G.adj y x := by
  rw [plan₁] at hy
  dsimp only at hy
  split at hy
  · rename_i hactive
    have hp : id₁ n (s,e) ∈ participants (singles A net bits L B) x := by
      rw [participants,mem_present,singles_id]
      exact hactive
    have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
    obtain ⟨hs,hm⟩ := h.participant h₀ hp
    obtain ⟨l,hl,hp'⟩ := Option.bind_eq_some_iff.mp hy
    rw [run₁_at hh] at hl
    have hb := h.base hs
    have hj : Reach G s x := by
      by_contra ha
      rw [h₀.miss ha] at hm
      exact hm.touch avoids_nil
    have he := hm.adj (h₀.hit hj).shortest.walk
    have hJ := one_legal he hf
    have hsnd := (hb.accurate h₀ e L B).sound_search hJ hg hn (hw _ hJ.valid hf)
    obtain ⟨_,p,hw',rfl⟩ := hsnd.actual hl
    have hlast := (parent_iff (π := fun _ _ => p) hw').mp hp'
    exact G.without_sub _ (hw'.mem_adj hlast.mem)
  · contradiction

structure Small (bits H : Nat) (r : Record n) : Prop where
  fits : FitsLabel bits r.val
  length : r.trail.length ≤ H

theorem small_record (hg : Generated G w π) (hf : Fits G w π bits)
    (hj : Reach G s x) (H : Nat) : Small bits H (record w H (π s x)) := by
  have hl := List.Nodup.length_le_card (hg.hit hj).shortest.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Fintype.card_fin] at hl
  exact ⟨⟨by simp [record,label];omega,hf hj⟩,tail_length _ _⟩

theorem ExactRows.base_small (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hf : Fits G w (ρ []) bits) (hr : baseTable A H x s = some r) :
    Small bits H r := by
  obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hj,rfl⟩ := ((h.base (h.source hb)).record_iff hg).mp hr
  exact small_record hg hf hj H

theorem ExactRows.records_small (h : ExactRows G ρ w S A)
    (hg : Generates G f w ρ) (hn : Incoming G w net) (hf : 1 ≤ f)
    (hw : FamilyFits G ρ w f bits)
    (hh : NoOverflow (singles A net bits H B) (H+B) cap a)
    {i : Fin (addresses₁ n)}
    (hr : records A (run₁ A net bits H B cap a) H B x i = some r) :
    Small bits H r := by
  obtain ⟨⟨s,e⟩,rfl⟩ := (id₁ n).surjective i
  simp only [records,sparse,Equiv.symm_apply_apply,intermediate_eq hh] at hr
  split at hr
  · obtain ⟨_,ha⟩ := row_nonempty hr
    obtain ⟨p,hp,rfl⟩ := (h.base (h.source ha)).recorded hg hn hf hw H B x e r hr
    rw [lowerRows] at hr
    split at hr
    · rename_i ht
      have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
      obtain ⟨hj,hl⟩ := ((h.base (h.source ha)).tested_iff h₀).mp ht
      have he := hl.adj (h₀.hit hj).shortest.walk
      have hJ := one_legal he hf
      obtain ⟨he',heq⟩ := ((h.base (h.source ha)).one_record hg hn he hf
        (hw _ hJ.valid hf)).mp hr
      rw [heq]
      exact small_record (hg _ hJ.valid hf) (hw _ hJ.valid hf) he'.joined _
    · exact h.base_small (hg [] (by simp [Valid]) (Nat.zero_le _))
        (hw [] (by simp [Valid]) (Nat.zero_le _)) hr
  · contradiction

end RestorableShortestPaths.Distributed.Truncated
