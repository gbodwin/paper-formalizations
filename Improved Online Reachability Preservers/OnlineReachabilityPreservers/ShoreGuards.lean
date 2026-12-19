import OnlineReachabilityPreservers.ShoreFresh

/-! Choose a longest chain in each direction at every marked position.
A cut makes all those auxiliary labels unavailable, so a retained walk
can be rebuilt with fresh witnesses. Any earlier exclusions continue to
hold in the rebuilt chains. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour Comparison
variable {n p W g q : ℕ} {src rows mid : Family n p} {i : Fin p} {x y : Fin n}

theorem Across.ends_mem (e : Across src rows W g i x y) : x ∈ rows i ∧ y ∈ rows i := by
  rcases e.1.2 with ⟨_,⟨_,_,h⟩,_⟩ | ⟨_,⟨_,_,h⟩,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,yv,wx,_⟩ := h
    exact ⟨wx.2.1,yv.2.1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,yv,wx,_⟩ := h
  exact ⟨yv.1,wx.1⟩

def Available (E : Fin n → Fin n → Finset (Fin p) → Prop) (mid : Family n p)
    (x y : Fin n) (S : Finset (Fin p)) :=
  E x y S ∧ ∀ j ∈ S, mid j ≠ []

theorem Fresh.avoids {E : Fin n → Fin n → Finset (Fin p) → Prop}
    {S F : Finset (Fin p)} (e : Fresh (Available E mid) q x S)
    (off : ∀ j ∈ F, mid j = []) : Fresh E q x S ∧ Disjoint S F := by
  induction q generalizing x S with
  | zero =>
    have h : S = ∅ := e
    exact ⟨h,by simp [h]⟩
  | succ q ih =>
    obtain ⟨z,A,B,⟨step,on⟩,tail,apart,rfl⟩ := e
    obtain ⟨t,dis⟩ := ih tail
    exact ⟨⟨z,A,B,step,t,apart,rfl⟩,disjoint_union_left.mpr
      ⟨disjoint_left.mpr (fun {_} a b => on _ a (off _ b)),dis⟩⟩

def Both (src rows : Family n p) (W g q : ℕ) (i : Fin p) (x : Fin n) (F : Finset (Fin p)) :=
  (∃ A, Fresh (Using src rows W g i) q x A ∧ Disjoint A F) ∧
  (∃ B, Fresh (flip (Using src rows W g i)) q x B ∧ Disjoint B F)

theorem guard_cut (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (mid i).Sublist (rows i))
    (src : Family n p) (W g : ℕ) (pq : 0 < q) :
    ∃ out : Family n p, (∀ i, (out i).Sublist (mid i)) ∧ mass mid ≤ 4*(8*q)*mass out ∧
      ∀ i x, Hub src out W g q i x → ∀ F, (∀ j ∈ F, mid j = []) →
        Both src rows W g q i x F := by
  let E := Using src rows W g
  have size (i x y A) (e : Available (E i) mid x y A) : i ∉ A ∧ A.card ≤ 4 :=
    ⟨e.1.1,e.1.2.1⟩
  choose L lo ls lc using fun i x => longest (Available (E i) mid) q x i (size i)
  choose R ro rs rc using fun i x => longest (Available (flip (E i)) mid) q x i
    (fun u v => size i v u)
  let bad (a : Fin p × Fin n) := L a.1 a.2 ∪ R a.1 a.2
  have off (a) : a.1 ∉ bad a := fun h => (mem_union.mp h).elim (lo _ _) (ro _ _)
  have few (a) : (bad a).card ≤ 8*q := (card_union_le ..).trans
    ((Nat.add_le_add (ls _ _) (rs _ _)).trans (by omega))
  obtain ⟨out,part,keep,avoid⟩ := cut_incidence Prod.fst (fun i => (sub i).nodup (ss i))
    (by positivity : 0 < 8*q) bad off few
  refine ⟨out,part,keep,?_⟩
  intro i x h F absent
  have step {u v} (e : Across src out W g i u v) :
      ∃ A, Available (E i) mid u v A ∧ Disjoint A (L i v) ∧ Disjoint A (R i u) := by
    obtain ⟨A,useA,on⟩ := e.support ss (fun j => (part j).trans (sub j))
    have dis (w) (hw : w ∈ out i) : Disjoint A (bad (i,w)) := by
      refine disjoint_left.mpr fun {j} hj => ?_
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (on j hj)
      exact avoid i w hw j z hz
    refine ⟨A,⟨useA,?_⟩,(dis v e.ends_mem.2).mono_right subset_union_left,
      (dis u e.ends_mem.1).mono_right subset_union_right⟩
    intro j hj empty
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (on j hj)
    exact List.ne_nil_of_mem ((part j).subset hz) empty
  obtain ⟨A,a⟩ := extend_fresh (lc i)
    (fun _ _ e => (step e).imp fun _ h => ⟨h.1,h.2.1⟩) le_rfl h.1
  obtain ⟨B,b⟩ := extend_fresh (rc i)
    (fun _ _ e => (step e).imp fun _ h => ⟨h.1,h.2.2⟩) le_rfl h.2
  exact ⟨⟨A,a.avoids absent⟩,⟨B,b.avoids absent⟩⟩

end OnlineReachabilityPreservers.Shore
