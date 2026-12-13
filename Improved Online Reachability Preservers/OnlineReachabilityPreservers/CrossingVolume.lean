import OnlineReachabilityPreservers.CrossingTree
import OnlineReachabilityPreservers.MixedBlockMass
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Counting external paths at the fourth stage gives a seventh-power
estimate for positions equipped with a single return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset MixedBlock OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows src : Fin p → List (Fin n)}

theorem fourth_size {A : ℕ} (hn : 0 < n) (hp : 0 < p)
    (large : 96*max n p ≤ A)
    (treeBound : (A/(16*n)*(A/(48*p)))^3*(A/(16*n)) ≤ p) :
    A^7 ≤ 96^7*(n*p)^4 := by
  let D := A/(16*n)
  let L := A/(48*p)
  have upper {a : ℕ} (pos : 0 < a) (low : a ≤ A) : A ≤ 2*a*(A/a) := by
    have t := Nat.lt_mul_div_succ A pos
    rw [Nat.mul_add,Nat.mul_one] at t
    have : a ≤ a*(A/a) := Nat.le_mul_of_pos_right _ (Nat.div_pos low pos)
    rw [mul_assoc]
    omega
  have nd : A ≤ 2*(16*n)*D := upper (by positivity) (by omega)
  have pl : A ≤ 2*(48*p)*L := upper (by positivity) (by omega)
  calc
    _ = (A*A)^3*A := by ring
    _ ≤ (2*(16*n)*D*(2*(48*p)*L))^3*(2*(16*n)*D) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul nd pl) _) nd
    _ = 32^4*96^3*(n^4*p^3)*((D*L)^3*D) := by ring
    _ ≤ 32^4*96^3*(n^4*p^3)*p := Nat.mul_le_mul_left _ treeBound
    _ = (32^4*96^3)*(n*p)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem volume (ss : ∀ i, (src i).Nodup) (h : Core rows src k)
    (sub : ∀ i, (rows i).Sublist (src i)) (budget : 2*r+7 ≤ k)
    (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex src W) ≤ 3*p)
    (back : ∀ i x, x ∈ rows i →
      ∃ y a, Detour.Route src x y a ∧ a.Nodup ∧ a.length ≤ r ∧
        y ∈ src i ∧ block src W i y < block src W i x ∧ ∀ j ∈ a, rows j = []) :
    let A := ∑ i, (rows i).length
    96*max n p ≤ A → A^7 ≤ 96^7*(n*p)^4 := by
  intro A large
  let T := fun i => (rows i).toFinset
  let pieces := marked src W T
  have nd (j) : (pieces j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (ss j.fst))
  have dis {i j : ListBlockIndex src W} {x} (eq : i.fst = j.fst)
      (left : x ∈ pieces i) (right : x ∈ pieces j) : i = j := by
    by_contra ne
    exact splitListPaths_disjoint ne eq (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)
  have total : (∑ j, (pieces j).length) = A := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (src i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    have incl : T i ⊆ (src i).toFinset :=
      fun _ m => List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp m))
    exact (MixedBlock.mass _ (ss i) _ incl W).trans
      (List.toFinset_card_of_nodup ((sub i).nodup (ss i)))
  have good {j x y} (step : Before pieces j x y) : Leg rows src T r j.fst x y := by
    have original := (splitListPaths_disjointContiguousPieces src W).project ss
      (listBefore_of_sublist (paths := splitListPaths src W) (cut := pieces)
        (List.filter_sublist.nodup (ss j.fst)) List.filter_sublist step)
    obtain ⟨_,cx,mx⟩ := mem_marked.mp step.1
    obtain ⟨_,cy,my⟩ := mem_marked.mp step.2.1
    have hx : x ∈ rows j.fst := List.mem_toFinset.mp mx
    have hy : y ∈ rows j.fst := List.mem_toFinset.mp my
    obtain ⟨u,a,path,simple,len,on,lt,dead⟩ := back _ _ hy
    have lt' : block src W j.fst u < block src W j.fst x := lt.trans_eq (cy.trans cx.symm)
    exact ⟨⟨_,mx⟩,(listBefore_sublist_iff (ss _) (sub j.fst) hx hy).mpr original,
      _,_,⟨on,original.1,lt_of_not_ge fun ge => lt'.not_ge (Nat.div_le_div_right ge)⟩,
      path,simple,len,fun i m => by simp [T,dead i m]⟩
  apply fourth_size hn hp large
  let D := A/(16*n)
  let L := A/(48*p)
  have big : 4*(Fintype.card (ListBlockIndex src W)*L+n*D) < A := by
    have d : 16*n*D ≤ A := Nat.mul_div_le ..
    have l : 48*p*L ≤ A := Nat.mul_div_le ..
    have b := Nat.mul_le_mul_right L slots
    rw [mul_assoc] at d l
    rw [mul_assoc] at b
    omega
  obtain ⟨x,seed⟩ := fourth_root pieces nd Sigma.fst (fun {_ _ _} => dis) _ (fun {_ _ _} => good) (D := D) (L := L) (by rw [total];exact big)
  exact fourth_tree h budget hp (Nat.div_pos (by omega) (by positivity)) seed

end OnlineReachabilityPreservers.Crossing
