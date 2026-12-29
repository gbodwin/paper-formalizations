import TokenProof.Congestion
import Extension.Detour
open Finset SimpleGraph Amplification Amplification.Product Extension
open scoped Classical
namespace TokenProof
noncomputable section
variable {V R B : Type} {G : SimpleGraph V} {T : Finset V} {a h k : ℕ}
  [Fintype R] {f g : R → T} (P : Plan f g a h k)

omit [Fintype R] in
lemma count (hk : 0 < k) : (requests P hk).card ≤ T.card^k*(load h k*a) :=
  card_image_le.trans (by simp [UnitToken])

omit [Fintype R] in
theorem distinct (hk : 0 < k) (simple : Function.Injective (fun r => (f r,g r))) :
    a*T.card^k ≤ (requests P hk).card := by
  let i : Fin k := ⟨0,hk⟩
  have pos : 0 < load h k := by
    have le := mono (h := h) (Nat.zero_le k)
    rw [load] at le; exact le
  apply Nat.le_of_mul_le_mul_left _ pos
  have sz : load h k * (a*T.card^k) = (univ : Finset (UnitToken T a h k)).card := by
    simp [UnitToken]; ring
  rw [sz]
  apply card_le_mul_card_image
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  apply le_trans _ (show (fib (P.move i) (P.move i z)).card ≤ load h k by
    simpa [i] using (P.spread i (P.move i z)).2)
  apply card_le_card
  intro w hw
  have e := (mem_filter.mp hw).2
  have st : w.1 = z.1 := by
    funext j; apply Subtype.ext
    exact congrArg (fun u => (lay T k).x u.1 j) e
  have en : terminal P w = terminal P z := by
    funext j; apply Subtype.ext
    exact congrArg (fun u => (lay T k).x u.2 j) e
  apply mem.mpr
  apply Prod.ext
  · apply simple
    change (f (record P w i),g (record P w i)) = (f (record P z i),g (record P z i))
    rw [(links P w i).1,(links P z i).1,(links P w i).2.1,(links P z i).2.1,st,en]
  · rw [(links P w i).2.2,(links P z i).2.2,st,en]

variable [Fintype V] [Fintype B] [Nonempty B] (D : Ownership G f g B)
include D
omit [Fintype R] in
theorem missing (hk : 0 < k) (H : SimpleGraph (Node T k))
    (few : load h (k+k-1)*(H.edgeFinset.card*2) < T.card^k*(load h k*a)*Fintype.card B) :
    ∃ z : UnitToken T a h k, ∀ i : Fin k, ∃ e, LayerEdge i e ∧
      Requires (graph G T k) (first hk z.1) (last hk (terminal P z)) e ∧ e ∉ H.edgeSet := by
  by_contra! bad
  have good (z : UnitToken T a h k) : ∃ i : Fin k, ∀ b, (charge P D i z b).1 ∈ H.edgeSet := by
    have hr (i : Fin k) : G.Reachable (vec z.1 i) (vec (terminal P z) i) :=
      (base P D z i (Classical.arbitrary B)).1
    obtain ⟨i,hi⟩ := bad z
    exact ⟨i,fun b => hi _ (layer_map i _) (lifted_required hk hr i (base P D z i b))⟩
  choose l hl using good
  exact few.not_ge (account P D l H hl)

omit [Fintype R] in
theorem detour (hk : 0 < k) (hg : TwoColor G) (H : SimpleGraph (Node T k))
    (le : H ≤ graph G T k)
    (few : load h (k+k-1)*(H.edgeFinset.card*2) < T.card^k*(load h k*a)*Fintype.card B) :
    ∃ p ∈ requests P hk, (graph G T k).Reachable p.1 p.2 ∧
      (graph G T k).edist p.1 p.2 + ↑(2*k : ℕ) ≤ H.edist p.1 p.2 := by
  obtain ⟨z,m⟩ := missing P D hk H few
  obtain ⟨_,_,req,_⟩ := m ⟨0,hk⟩
  exact ⟨demand P hk z,mem_image_of_mem _ (mem_univ _),req.1,full_detour hk hg H le m⟩

omit [Fintype R] in
theorem amplify (hk : 0 < k) (hg : TwoColor G) (H : SimpleGraph (Node T k))
    (hs : Spans (graph G T k) H (requests P hk) (2*k-1)) :
    T.card^k*(load h k*a)*Fintype.card B ≤ load h (k+k-1)*(H.edgeFinset.card*2) := by
  by_contra! few
  obtain ⟨p,hp,reach,bad⟩ := detour P D hk hg H hs.1 few
  have no := bad.trans (hs.2 p hp)
  rw [← reach.coe_dist_eq_edist,← Nat.cast_add,← Nat.cast_add,ENat.natCast_le_natCast] at no
  omega
end
end TokenProof
