import RestorableShortestPaths.NameTransport
import RestorableShortestPaths.PortConclusion
namespace CheckCoordinates
open RestorableShortestPaths Distributed Preorder Local Truncated Blocks
open RestorableShortestPaths.Distributed.Additive
variable {n m c σ b f K D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
variable {α : Type} [Fintype α]

theorem count (H : Graph (Fin n)) (e : Fin n ≃ Fin n) :
    (edges (rename H e)).card = (edges H).card := by
  have h : edges (rename H e) = (edges H).image (Sym2.map e) := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [mem_edges, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨s(e.symm x,e.symm y),mem_edges.mpr ha,by simp⟩
      · rintro ⟨z,hz,he⟩
        have he' : Sym2.map e s(e.symm x,e.symm y) = s(x,y) := by simp
        have heq := Sym2.map.injective e.injective (he.trans he'.symm)
        rw [heq] at hz
        change H.adj (e.symm x) (e.symm y)
        exact (mem_edges (H := H) (x := e.symm x) (y := e.symm y)).mp hz
  rw [h,Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]

theorem mean (e : Fin n ≃ Fin n) (H : α → Graph (Fin n)) (h : Expected b c f K H) :
    Expected b c f K (fun z => rename (H z) e.symm) := by
  simpa only [Expected,count] using h

theorem result (e : Fin n ≃ Fin n) (S : Finset (Fin n)) (E : Finset (Arc (Fin n)))
    (h : Result (rename G e) (S.map e.toEmbedding) f σ b K E) :
    Result G S f σ b K (oldEdges e E) := by
  unfold Result
  rw [original_edges,count]
  exact ⟨original_preserver e _ S S h.1,h.2⟩

theorem notices (e : Fin n ≃ Fin n) (a : Notices n)
    (E : Finset (Arc (Fin n))) (h : Known (neighborImage P e) a E) :
    Known P (fun x y => a (e x) (e y)) (oldEdges e E) := by
  intro x y
  rw [original_edges]
  simpa [acknowledge,neighborImage,rename] using h (e x) (e y)

theorem full_preserver (e : Fin n ≃ Fin n) (S : Finset (Fin n))
    (v : α → Notices n) (cert : α → Prop)
    (hp : Input G P)
    (h : Usually n c (fun z => cert z ∧ Result (rename G e) (S.map e.toEmbedding)
      f σ b K (accepted (neighborImage P e) (v z)))) :
    Usually n c (fun z =>
      let E := oldEdges e (accepted (neighborImage P e) (v z))
      cert z ∧ Result G S f σ b K E ∧ Known P (fun x y => v z (e x) (e y)) E) := by
  apply h.mono
  intro z hz
  exact ⟨hz.1,result e S _ hz.2,notices e _ _ (accepted_known (input_rename hp e) (v z))⟩

theorem full_spanner (e : Fin n ≃ Fin n)
    (E : Coin n b × α → Finset (Arc (Fin n)))
    (v : Coin n b × α → Notices n) (cert : Coin n b × α → Prop)
    (h : Joint (rename G e) (neighborImage P e) b c f K E v cert) :
    let H := fun z : Coin n b × α => rename (assembled (neighborImage P e) (RestorableShortestPaths.Distributed.Sample.centers z.1) f (E z)) e.symm
    Usually n (c+1) (fun z => cert z ∧ Spanner G (H z) f 4 ∧
      (edges (H z)).card^(b+1) ≤
        (budget b c f K * coverLog n c * 2^(b+1))^(b+1) * n^(2*(b+1)-1) ∧
      ∀ x y, G.adj x y → (keep (neighborImage P e) (RestorableShortestPaths.Distributed.Sample.centers z.1) f (v z) (e x) (e y) = true
        ↔ (H z).adj x y)) ∧ Expected b c f K H := by
  refine ⟨h.1.mono ?_,mean e _ h.2⟩
  intro z hz
  refine ⟨hz.1,original_spanner e _ hz.2.1,?_,?_⟩
  · rw [count]
    exact hz.2.2.1
  · intro x y ha
    exact hz.2.2.2 (e x) (e y) (by simpa [rename] using ha)

#print axioms full_preserver
#print axioms full_spanner
end CheckCoordinates
