import EpicFail.AllPaths
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {h m D f : ℕ}

omit [Fintype V] in
theorem close_meets (S : Finset (List V × List V))
    (mem : ∀ u v w z p q c d, SCUM H r B h u v p q → SCUM H r B h w z c d →
      p.getLastD u = c.getLastD w → q.getLastD v = d.getLastD z →
      spine u v p q ≠ spine w z c d → r s(w,z) ≤ r s(u,v) →
      (spine u v p q,spine w z c d) ∈ S) :
    ∀ P Q, IsMeet H r B h P Q → (P,Q) ∈ symmClosure S := by
  rintro _ _ ⟨ne,u,v,w,z,p,q,c,d,hp,hq,eq,eq2,rfl,rfl⟩
  rcases le_total (r s(w,z)) (r s(u,v)) with le|le
  · exact Finset.mem_union_left _ (mem _ _ _ _ _ _ _ _ hp hq eq eq2 ne le)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(spine w z c d,spine u v p q),
    mem _ _ _ _ _ _ _ _ hq hp eq.symm eq2.symm ne.symm le,rfl⟩)

theorem all_odd_raw (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (bound : ∀ u, (incident H u).card ≤ D) (pos : 0 < h) :
    ∃ S : Finset (List V × List V),
      S.card ≤ 2*(H.card*(2*((m+1)*(2*((2*h-1)*positionCost h m D))))) ∧
      ∀ P Q, IsMeet H r B h P Q → (P,Q) ∈ S := by
  choose T cap mem using orientation simple hi hd sparse bound pos
  let U := fun u v => both (insert s(u,v) (partners B s(u,v))) (T u v)
  refine ⟨symmClosure (both H U),(closure_bound _).trans (Nat.mul_le_mul_left _ ?_),
    close_meets _ ?_⟩
  · apply two_bound
    intro u v he
    exact (two_bound _ _ (fun x y _ => cap u v x y)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (sparse _ he))))
  intro u v w z p q c d hp hq eq eq2 ne le
  obtain ⟨x,y,a,b,he,hm,ia,ib,sum,hx,hy⟩ := marked simple hi hd hp hq eq eq2 le
  rw [hm] at ne ⊢
  exact two_mem hp.middle (two_mem he (mem _ _ _ _ _ _ _ _ hp he ia ib sum hx hy ne))

/-- Lemma 4.6, covering the entire family. The two orders of the pair
and the two traversal directions may all be counted. -/
theorem lemma_four_six (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (sparse : ∀ a ∈ H, (partners B a).card ≤ 4*f)
    (bound : ∀ u, (incident H u).card ≤ 24*D) (pos : 0 < h) (hf : 1 ≤ f) :
    ∃ S : Finset (List V × List V),
      S.card ≤ 2*(meetFactor h * H.card *
        (f^(2*h+1)*D^(2*h+1-3) + f^(h+1)*D^(2*h+1-2))) ∧
      ∀ P Q, IsMeet H r B h P Q → (P,Q) ∈ S := by
  obtain ⟨S,cap,mem⟩ := all_odd_raw simple hi hd sparse bound pos
  refine ⟨S,cap.trans (le_trans ?_ (Nat.mul_le_mul_left 2 (normalize hf h D H.card))),mem⟩
  exact le_of_eq (by ring)

end EpicFail.Odd
