import OnlineReachabilityPreservers.BiregularBridgeFreePaths
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Repeat a template in high-girth supports with uniform vertex degrees. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Every template role can be assigned bijectively from owners to vertex
labels while each owner sees all roles in its own high-girth support. -/
theorem exists_balanced_role_supports (U : Type) [Fintype U] [Nonempty U] (radius : ℕ) :
    ∃ N : ℕ, 0<N ∧ ∃ (supports : Fin N → List (Fin N)) (embed : Fin N → U ↪ Fin N),
      (∀ g u, embed g u∈supports g) ∧ (∀ u, Function.Bijective (fun g => embed g u)) ∧
      (radius:ℕ∞)<(pathIncidenceGraph supports).egirth := by
  classical
  let D := Fintype.card U
  have dPos : 0<D := Fintype.card_pos
  let _ : NeZero D := ⟨dPos.ne'⟩
  let G := ReducedWordGroup (D*D) radius
  let _ : Fintype (ReducedWordBall (D*D) radius) := Fintype.ofFinite _
  let _ : Fintype G := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (D*D) radius)))
  let N := D*Fintype.card G
  have positive : 0<N := Nat.mul_pos dPos (Fintype.card_pos_iff.mpr ⟨1⟩)
  let labels : Fin D × G ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let name : U ≃ Fin D := Fintype.equivFin U
  let raw : Fin D × G → List (Fin D × G) := reducedWordBipartiteSupport
  let supports (g : Fin N) := (raw (labels.symm g)).map labels
  have girth : (radius:ℕ∞)<(pathIncidenceGraph supports).egirth := by
    refine (reducedWordBipartiteSupport_egirth D D radius).trans_le
      (pathIncidenceGraph_egirth_le_of_embedding labels.symm labels.symm labels.symm.injective
        labels.symm.injective ?_)
    intro owner v on
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp on
    simpa only [Equiv.symm_apply_apply] using hx
  let perm (a b : Fin D) : G := reducedWordPermutation (finProdFinEquiv (a,b))
  let point (u : U) : (Fin D × G) ≃ (Fin D × G) :=
    { toFun := fun o => (name u-o.1,perm o.1 (name u-o.1)*o.2)
      invFun := fun x => (name u-x.1,perm (name u-x.1) x.1*x.2)
      left_inv := fun o => by
        simp only [sub_sub_cancel]
        exact Prod.ext rfl (by unfold perm; rw [← mul_assoc,reducedWordPermutation_square,one_mul])
      right_inv := fun x => by
        simp only [sub_sub_cancel]
        exact Prod.ext rfl (by unfold perm; rw [← mul_assoc,reducedWordPermutation_square,one_mul]) }
  let embed (g : Fin N) : U ↪ Fin N :=
    ⟨fun u => labels (point u (labels.symm g)),fun u v same => by
      have layer := congrArg Prod.fst (labels.injective same)
      change name u - (labels.symm g).1 = name v - (labels.symm g).1 at layer
      have restored := congrArg (· + (labels.symm g).1) layer
      exact name.injective (by simpa using restored)⟩
  have covered (g : Fin N) (u : U) : embed g u∈supports g :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨name u-(labels.symm g).1,rfl⟩,rfl⟩
  have balanced (u : U) : Function.Bijective (fun g => embed g u) :=
    ((labels.symm.trans (point u)).trans labels).bijective
  exact ⟨N,positive,supports,embed,covered,balanced,girth⟩

/-- When each role reaches every vertex exactly once, the degree of
each vertex in the lifted family equals the local template mass. -/
theorem supportTemplateRows_occurrences_of_balanced_roles {n t : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [DecidableEq V] (template : Fin t → List U) (embed : Fin n → U ↪ V)
    (simple : ∀ i, (template i).Nodup) (balanced : ∀ u, Function.Bijective (fun g => embed g u))
    (v : V) :
    (occurrences (fun i => (supportTemplateRows template embed i).toFinset) v).card =
      ∑ i, (template i).length := by
  classical
  let index : Fin n × Fin t ≃ Fin (n*t) := finProdFinEquiv
  choose owner reaches using fun u => (balanced u).2 v
  let mark (a : Fin t × U) := index (owner a.2,a.1)
  have distinct : Set.InjOn mark ↑(pieceIncidences template univ) := by
    intro a _ b _ equal
    have pairEq := index.injective equal
    have sameRow : a.1=b.1 := congrArg Prod.snd pairEq
    have sameOwner : owner a.2=owner b.2 := congrArg Prod.fst pairEq
    have sameRole : a.2=b.2 := (embed (owner a.2)).injective (by
      refine (reaches a.2).trans ?_
      rw [sameOwner]
      exact (reaches b.2).symm)
    exact Prod.ext sameRow sameRole
  have rows : occurrences (fun i => (supportTemplateRows template embed i).toFinset) v =
      (pieceIncidences template univ).image mark := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,mem_image,mem_pieceIncidences,mem_univ,true_and]
    constructor
    · intro on
      change v∈(template (index.symm i).2).map (embed (index.symm i).1) at on
      obtain ⟨u,fromRow,lands⟩ := List.mem_map.mp on
      have reached : owner u=(index.symm i).1 := (balanced u).1 ((reaches u).trans lands.symm)
      exact ⟨((index.symm i).2,u),fromRow,by
        change index (owner u,(index.symm i).2)=i
        rw [reached,index.apply_symm_apply]⟩
    · rintro ⟨⟨j,u⟩,fromRow,rfl⟩
      change v∈(template (index.symm (index (owner u,j))).2).map (embed (index.symm (index (owner u,j))).1)
      rw [index.symm_apply_apply]
      exact List.mem_map.mpr ⟨u,fromRow,reaches u⟩
  rw [rows,card_image_of_injOn distinct, pieceIncidences_card simple]

end OnlineReachabilityPreservers
