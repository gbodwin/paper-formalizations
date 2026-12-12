import OnlineReachabilityPreservers.FountainOrder

/-! Give the example an arbitrary disjoint regular component, numbering
the private rows first, then the common path, then the second family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {m q : ℕ}

abbrev count (m q : ℕ) := m*8+1+q
abbrev size (m q : ℕ) := 2*m+4+m*4+q

def numbering (m q : ℕ) : I m ⊕ Fin q ≃ Fin (count m q) :=
  (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

def labels (m q : ℕ) : V m ⊕ Fin q ≃ Fin (size m q) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

def name (q : ℕ) (j : I m) := numbering m q (.inl j)
def point (q : ℕ) (z : V m) := labels m q (.inl z)

theorem earlier (q : ℕ) (i : Fin m) (a : Fin 8) : name q (leg i a) < name q P := by
  simp [name,numbering,leg,P,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.lt_def]
  omega

theorem apex (q : ℕ) (i : Fin m) : name q (leg i 6) < name q (leg i 7) := by
  simp [name,numbering,leg,finSumFinEquiv_apply_left,Fin.lt_def,finProdFinEquiv_apply_val]

def family (m : ℕ) (f : Fin q → List (Fin q)) (j : Fin (count m q)) :=
  (sumListRows rows f ((numbering m q).symm j)).map (labels m q)

variable (f : Fin q → List (Fin q))

theorem original (j : I m) : family m f (name q j) = (rows j).map (point q) := by
  simp [family,name,sumListRows,List.map_map,point,Function.comp_def]

theorem total (m : ℕ) : (∑ j, (family m f j).length) = 18*m+4 + ∑ i, (f i).length := by
  simp only [family,List.length_map]
  rw [Equiv.sum_comp (numbering m q).symm (fun i => (sumListRows rows f i).length),
    Fintype.sum_sum_type]
  simp only [sumListRows,List.length_map,mass]

private theorem disjoint_valid (well : ∀ i, f i ≠ [] ∧ (f i).Nodup) (j : I m ⊕ Fin q) :
    sumListRows rows f j ≠ [] ∧ (sumListRows rows f j).Nodup := by
  rcases j with i|i
  · exact ⟨by simpa [sumListRows] using (valid i).1,(valid i).2.map Sum.inl_injective⟩
  exact ⟨by simpa [sumListRows] using (well i).1,(well i).2.map Sum.inr_injective⟩

theorem simple (well : ∀ i, f i ≠ [] ∧ (f i).Nodup) (j : Fin (count m q)) :
    family m f j ≠ [] ∧ (family m f j).Nodup := by
  have h := disjoint_valid f well ((numbering m q).symm j)
  exact ⟨by simpa [family] using h.1,h.2.map (labels m q).injective⟩

theorem injective (m : ℕ) (inj : Function.Injective f) : Function.Injective (family m f) := by
  suffices distinct' : Function.Injective (sumListRows (rows (m := m)) f) from
    (List.map_injective_iff.mpr (labels m q).injective).comp (distinct'.comp (numbering m q).symm.injective)
  have apart (i : I m) (j : Fin q) : sumListRows rows f (.inl i) ≠ sumListRows rows f (.inr j) := by
    intro e
    obtain ⟨a,on⟩ := List.exists_mem_of_ne_nil _ (valid i).1
    have hit : Sum.inl a ∈ sumListRows rows f (.inr j) := e ▸ List.mem_map_of_mem on
    simp [sumListRows] at hit
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (distinct ((List.map_injective_iff.mpr Sum.inl_injective)
      (show (rows i).map Sum.inl = (rows j).map Sum.inl from eq)))
  · exact (apart i j eq).elim
  · exact (apart j i eq.symm).elim
  exact congrArg Sum.inr (inj ((List.map_injective_iff.mpr Sum.inr_injective)
    (show (f i).map Sum.inr = (f j).map Sum.inr from eq)))

theorem free (m : ℕ) (well : ∀ i, f i ≠ [] ∧ (f i).Nodup) {k : ℕ}
    (ok : BridgeFree (Before f) k) : HalfBridgeFree (Before (family m f)) k := by
  intro d bound b early
  let e := numbering m q
  let l := labels m q
  have undo (i) : (family m f i).map l.symm = sumListRows rows f (e.symm i) := by
    simp [family,l,e,List.map_map]
  let a : Bridge (Before (fun i => sumListRows rows f (e.symm i))) d :=
    b.mapVertices l.symm l.symm.injective (fun i _ _ step' => by
      simpa only [SourceAudit.BeforeIn,undo] using listBefore_map l.symm
        ((undo i).symm ▸ (disjoint_valid f well (e.symm i)).2) step')
  let c : Bridge (Before (sumListRows (rows (m := m)) f)) d :=
    a.mapPaths e.symm e.symm.injective fun _ _ _ h => h
  have lt : e (c.arc (Fin.last d)) < e c.river := by
    simpa only [c,a,Bridge.mapVertices,Bridge.mapPaths,Function.comp_apply,Equiv.apply_symm_apply] using early
  rcases r : c.river with i|i
  · obtain ⟨localB,river,arcs,_⟩ :=
      sumListRows_project_bridge_left (fun j => (valid j).2) c r
    obtain ⟨j,a1,a2⟩ := arrival localB
    rw [← river,← arcs,a1,a2] at lt
    exact (apex q j).asymm lt
  obtain ⟨localB,_⟩ :=
    sumListRows_project_bridge_right (fun j => (valid j).2) (fun j => (well j).2) c r
  exact (ok bound).false localB

end OnlineReachabilityPreservers.Fountain
