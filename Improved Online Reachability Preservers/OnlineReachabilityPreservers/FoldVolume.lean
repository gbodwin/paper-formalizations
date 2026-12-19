import OnlineReachabilityPreservers.FoldTree

/-! Count a selection of crossing positions, allowing its auxiliary
paths to be shared across the entire selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Finset MixedBlock Detour OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p k r W : ℕ} {rows kept : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}

def Outside (rows : Fin p → List (Fin n)) (W r : ℕ) (T : Fin p → Finset (Fin n)) :=
  ∀ i x, x ∈ T i → ∃ y a, Route rows x y a ∧ a.Nodup ∧ a.length ≤ r ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x ∧ ∀ j ∈ a, T j = ∅

theorem volume (ss : ∀ i, (rows i).Nodup) (h : Crossing.Core kept rows k) (budget : 2*r+6 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p)
    (s : Outside rows W r T) (on : ∀ i, ∀ x ∈ T i, x ∈ kept i) :
    let A := ∑ j, (marked rows W T j).length
    72*max n p ≤ A → A^6 ≤ 72^6*(n^4*p^3) := by
  intro A large
  let pieces := marked rows W T
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (ss j.fst))
  have dis {i j : ListBlockIndex rows W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have good {j x y} (step : Before pieces j x y) : Crossing.Leg kept rows T r j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces rows W).project ss
      (listBefore_of_sublist (paths := splitListPaths rows W) (cut := pieces)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    obtain ⟨_,bx,hx⟩ := mem_marked.mp step.1
    obtain ⟨_,by',hy⟩ := mem_marked.mp step.2.1
    obtain ⟨v,a,path,nd,len,hit,low,off⟩ := s _ _ hy
    unfold block at low
    rw [← bx.trans by'.symm] at low
    have earlier : Before rows j.fst v x :=
      ⟨hit,original.1,lt_of_not_ge fun ge => low.not_ge (Nat.div_le_div_right ge)⟩
    refine ⟨⟨_,hy⟩,?_,_,_,earlier,path,nd,len,off⟩
    rcases listBefore_total (paths := kept) (on _ _ hx) (on _ _ hy)
        (listBefore_ne original) with e|e
    · exact e
    exact (original.2.2.not_ge (h.project e).2.2.le).elim
  apply Cascade.size hn hp large
  let D := A/(12*n)
  let L := A/(36*p)
  have big : 3*(Fintype.card (ListBlockIndex rows W)*L+n*D) < A := by
    have d : 12*n*D ≤ A := Nat.mul_div_le ..
    have l : 36*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l
    rw [mul_assoc] at b
    omega
  obtain ⟨x,seed⟩ := Cascade.root pieces nd Sigma.fst (fun {_ _ _} => dis) _ (fun {_ _ _} => good) big
  exact tree h budget hp seed

end OnlineReachabilityPreservers.Fold
