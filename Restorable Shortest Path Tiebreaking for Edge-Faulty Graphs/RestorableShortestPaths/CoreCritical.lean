import RestorableShortestPaths.CoreSupport

/-!
# Separating distributed jobs and sampled-source trees

A critical job must have a bounded distance increase, and every omitted
failure must occur near the end of the corresponding lower-fault route.
This criterion is orientation-invariant. A sample need only hit the at
most n² support sets, independently of the number of possible jobs.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Counting

universe u
variable {V : Type u} {G : Graph V} {ρ : Family V} {s t x : V} {f k L : Nat}
  {F K : Route V} {S R : Finset V} {e : Arc V}

def Near (G : Graph V) (ρ : Family V) (L : Nat) (s t : V) (F : Route V) : Prop :=
  ∀ e K, Valid G (e::K) → (e::K).length = F.length →
    G.without (e::K) = G.without F → Window L (ρ K s t) e

structure Critical (G : Graph V) (ρ : Family V) (L : Nat) (s t : V) (F : Route V) : Prop where
  valid : Valid G F
  joined : Reach (G.without F) s t
  near : Near G ρ L s t F
  cap : (ρ F s t).length ≤ (ρ [] s t).length + 2*L*F.length

def LocalPred (G : Graph V) (ρ : Family V) (k L : Nat) (S : Finset V) (t x : V) : Prop :=
  ∃ s ∈ S, ∃ F, F.length = k+1 ∧ Critical G ρ L s t F ∧ Ends (ρ F s t) x t

theorem LocalPred.pred (h : LocalPred G ρ k L S t x) : Pred G ρ (k+1) S t x := by
  obtain ⟨s,hs,F,hf,hc,he⟩ := h
  exact ⟨s,hs,F,hc.valid,hf.le,hc.joined,he⟩

variable [Fintype V]

def Hits (G : Graph V) (ρ : Family V) (k L : Nat) (R : Finset V) : Prop :=
  ∀ t x, L ≤ (support G ρ k t x).card → ∃ z ∈ R, z ∈ support G ρ k t x

variable [DecidableEq V]

theorem Hits.pred (h : Hits G ρ k L R) (hl : L ≤ (support G ρ k t x).card) :
    Pred G ρ k (S ∪ R) t x := by
  obtain ⟨z,hz,hh⟩ := h t x hl
  obtain ⟨s,hs,hp⟩ := mem_support.mp hh
  rw [Finset.mem_singleton] at hs
  subst s
  exact ⟨z,Finset.mem_union_right S hz,hp⟩

theorem split_pred (hr : RPTS G (k+1) ρ) (hs : Stable G (k+1) ρ)
    (hi : SetIndexed G (k+1) ρ) (hc : FamilyConsistent G (k+1) ρ) (hit : Hits G ρ k L R)
    (h : Pred G ρ (k+1) S t x) :
    Pred G ρ k (S ∪ R) t x ∨ LocalPred G ρ k L S t x := by
  obtain ⟨s,hS,F,hv,hf,hj,he⟩ := h
  have hS' := Finset.mem_union_left R hS
  by_cases hl : L ≤ (support G ρ k t x).card
  · exact .inl (hit.pred hl)
  by_cases hk : F.length ≤ k
  · exact .inl ⟨s,hS',F,hv,hk,hj,he⟩
  have hlen : F.length = k+1 := by omega
  by_cases hpred : Pred G ρ k (S ∪ R) t x
  · exact .inl hpred
  refine .inr ⟨s,hS,F,hlen,⟨hv,hj,?_,?_⟩,he⟩
  · intro e K hv' hf' heq
    have hk' : K.length = k := Nat.succ.inj (hf'.trans hlen)
    have hlen' := hf'.le.trans hf
    have hj' : Reach (G.without (e::K)) s t := heq.symm ▸ hj
    have hρ := hi _ _ hv' hlen' hv hf heq
    have he' : Ends (ρ (e::K) s t) x t := by rwa [hρ]
    by_cases ha : Avoids (ρ K s t) e
    · apply False.elim
      apply hpred
      refine ⟨s,hS',K,hv'.tail,hk'.le,hj'.mono (fun h => h.1),?_⟩
      rwa [hs K hv'.tail (by omega) e (hv' _ List.mem_cons_self) s t ha]
    by_contra hn
    obtain ⟨hlong,hh⟩ := outside_lift hr hs hv' hlen' hj' ha hn
    exact hl (hh.many hr hc hv' hlen' hv'.tail hk'.le hj' he' hlong.le)
  · exact Nat.le_of_not_gt fun hg => hl (gap_many hr hs hi hc hv hf hf hj he hg)

noncomputable def localEdges (G : Graph V) (ρ : Family V) (k L : Nat) (S : Finset V) :
    Finset (Arc V) := by
  classical
  exact Finset.univ.filter fun a => LocalPred G ρ k L S a.2 a.1

omit [DecidableEq V] in
@[simp] theorem mem_localEdges : (x,t) ∈ localEdges G ρ k L S ↔ LocalPred G ρ k L S t x := by
  classical
  simp [localEdges]

theorem local_sub : localEdges G ρ k L S ⊆ overlay G ρ (k+1) S := by
  rintro ⟨x,t⟩ h
  exact mem_overlay.mpr (mem_localEdges.mp h).pred

theorem split_overlay (hr : RPTS G (k+1) ρ) (hs : Stable G (k+1) ρ)
    (hi : SetIndexed G (k+1) ρ) (hc : FamilyConsistent G (k+1) ρ) (hit : Hits G ρ k L R) :
    overlay G ρ (k+1) S ⊆ overlay G ρ k (S ∪ R) ∪ localEdges G ρ k L S := by
  rintro ⟨x,t⟩ h
  exact Finset.mem_union.mpr
    ((split_pred hr hs hi hc hit (mem_overlay.mp h)).imp mem_overlay.mpr mem_localEdges.mpr)

end RestorableShortestPaths.Distributed.Truncated
