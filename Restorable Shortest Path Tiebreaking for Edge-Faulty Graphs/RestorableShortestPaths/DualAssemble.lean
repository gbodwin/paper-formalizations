import RestorableShortestPaths.HighFailures
import RestorableShortestPaths.CoreApplications
import RestorableShortestPaths.PreferredOverlay

namespace RestorableShortestPaths.InternalFaults

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Graph V} {S : Finset V} {f C : Nat}

def collected (A : V → Finset V) : Finset (Arc V) :=
  Finset.univ.biUnion fun t => (A t).image (fun x => (x,t))

theorem assemble (A : V → Finset V) (adj : ∀ t,∀ x∈A t,G.adj x t)
    (good : ∀ t,∀ s∈S,∀ F,Valid G F → F.length≤f → Serves G (A t) s t F) :
    Preserver G (graphOf (collected A)) S Finset.univ f := by
  classical
  have mem (x t : V) : (x,t)∈collected A ↔ x∈A t := by simp [collected]
  have subgraph : Subgraph (graphOf (collected A)) G := by
    intro x t h
    rcases h.2 with h|h
    · exact adj t x ((mem x t).mp h)
    · exact G.symm (adj x t ((mem t x).mp h))
  refine ⟨subgraph,?_⟩
  intro F valid small s hs t _
  have chooseRoute (z : V) : ∃ p : Route V, Reach (G.without F) s z →
      Shortest (G.without F) s z p ∧ ∀ x, Ends p x z → x∈A z := by
    by_cases h : Reach (G.without F) s z
    · by_cases eq : s=z
      · subst z
        exact ⟨[],fun _ => ⟨.nil _,by rintro _ ⟨p,hp⟩;simp at hp⟩⟩
      obtain ⟨p,x,hp,he,hx⟩ := good z s hs F valid small h eq
      exact ⟨p,fun _ => ⟨hp,fun y hy => he.unique hy ▸ hx⟩⟩
    exact ⟨[],fun hr => False.elim (h hr)⟩
  choose path cert using chooseRoute
  apply distance_of_witness (Subgraph.without subgraph F)
  apply Preferred.assemble (Subgraph.without subgraph F) (fun _ => path) s
    (fun z hr => (cert z hr).1) _ t
  intro z x hr he
  have ha := (Graph.without_adj F).mp ((cert z hr).1.walk.mem_adj he.mem)
  exact (Graph.without_adj F).mpr ⟨⟨fun eq => G.loopless (eq ▸ ha.1),
    Or.inl ((mem _ _).mpr ((cert z hr).2 x he))⟩,ha.2⟩

theorem parameterized (L : Nat)
    (h : ∀ t, ∃ A : Finset V, L*A.card≤C*(Fintype.card V+S.card*L^3) ∧
      (∀ x∈A,G.adj x t) ∧ ∀ s∈S,∀ F,Valid G F → F.length≤f → Serves G A s t F) :
    ∃ H, Preserver G H S Finset.univ f ∧
      L*(edges H).card≤Fintype.card V*C*(Fintype.card V+S.card*L^3) := by
  choose A hA using h
  refine ⟨_,assemble A (fun t => (hA t).2.1) (fun t => (hA t).2.2),?_⟩
  apply (Nat.mul_le_mul_left L ((graphOf_count (collected A)).trans Finset.card_biUnion_le)).trans
  rw [Finset.mul_sum,Nat.mul_assoc (Fintype.card V)]
  apply le_trans (Finset.sum_le_sum (g := fun _ => C*(Fintype.card V+S.card*L^3))
    (fun t _ => (Nat.mul_le_mul_left L Finset.card_image_le).trans (hA t).1))
  simp

theorem cube_bound (h : ∀ L : Nat, 0 < L → ∀ t, ∃ A : Finset V,
    L*A.card ≤ C*(Fintype.card V + S.card*L^3) ∧ (∀ x ∈ A, G.adj x t) ∧
    ∀ s ∈ S, ∀ F : Route V, Valid G F → F.length ≤ f → Serves G A s t F) :
    ∃ H, Preserver G H S Finset.univ f ∧
      (edges H).card^3 ≤ (4*C)^3 * Fintype.card V^5 * S.card := by
  classical
  by_cases hs : 0 < S.card
  · let possible (m : Nat) := ∃ H, Preserver G H S Finset.univ f ∧ (edges H).card=m
    have ex : ∃ m,possible m := by
      obtain ⟨H,hH,_⟩ := parameterized 1 (h 1 (by decide))
      exact ⟨_,H,hH,rfl⟩
    obtain ⟨H,hpres,he⟩ := Nat.find_spec ex
    have hl (L : Nat) (hL : 0<L) :
        L*(edges H).card ≤ Fintype.card V*C*(Fintype.card V+S.card*L^3) := by
      obtain ⟨J,pj,lj⟩ := parameterized L (h L hL)
      rw [he]
      exact (Nat.mul_le_mul_left L (Nat.find_min' ex (show possible (edges J).card from ⟨J,pj,rfl⟩))).trans lj
    have hc := Counting.optimize hs S.card_le_univ (by decide : 0 < 3) hl
    refine ⟨H,hpres,hc.trans (le_of_eq ?_)⟩
    rw [show 4 * (Fintype.card V * C) = (4*C) * Fintype.card V by ac_rfl,
      Nat.mul_pow (4*C),Nat.mul_assoc ((4*C)^3),← Nat.pow_add]
  · have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    have hsub : Subgraph (graphOf (∅ : Finset (Arc V))) G := by
      intro x y ha
      simpa using ha.2
    have hz := graphOf_count (∅ : Finset (Arc V))
    rw [Finset.card_empty] at hz
    exact ⟨_,⟨hsub,fun _ _ _ _ hs => False.elim (Finset.notMem_empty _ hs)⟩,
      by simp [Nat.eq_zero_of_le_zero hz]⟩

end RestorableShortestPaths.InternalFaults
