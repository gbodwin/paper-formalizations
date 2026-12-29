import PathDiscrepancy.Raw
import PathDiscrepancy.PairedGraphs
import PathDiscrepancy.Shortcuts

/-! Retain the actual distinguished geodesics in the all-pairs table.
This construction uses only the external lattice input. -/
namespace PathDiscrepancy.Grid
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {n : ℕ}

theorem Input.rising (h : Input R 1048576 2 n) (i : ℕ) (hi : i ∈ h.P) :
    (walks h.L h.j h.f i).Pairwise (fun x y => x.1 < y.1) := by
  let _ : IsTrans Node (fun x y => x.1 < y.1) := ⟨fun _ _ _ a b => lt_trans a b⟩
  obtain ⟨b,s,t,r⟩ := h.routes i hi
  apply List.isChain_iff_pairwise.mp
  apply r.2.2.imp
  rintro u v ⟨_,_,e,_,rfl,rfl,_⟩
  exact Nat.lt_succ_self _

theorem Input.raw_paths (h : Input R 1048576 2 n)
    (layers : 1 < h.L) (unit : 1 ≤ h.D) :
    ∃ (C : Finset R) (K : Finset (Site C)) (f : Node → K)
      (a : K → K → Prop) (w : K → K → R) (T : K → K → List K),
      K.card = h.L*h.m ∧ Set.InjOn f (nodes h.L h.m) ∧ Shortcuts.System a w T ∧
      ∀ i ∈ h.P, Geodesic a w ((walks h.L h.j h.f i).map f) := by
  classical
  let S := nodes h.L h.m
  let E := lattice h.L h.m h.D
  obtain ⟨C,loc,_,draw,_,_,_⟩ := make_drawing h.ψ S 0 ∅ (by simp)
  let K := S.image loc
  have card : K.card = h.L*h.m := (card_image_of_injOn draw.inj).trans (count_nodes _ _)
  obtain ⟨i,hi⟩ := card_pos.mp h.pos
  have large : 0 < K.card := by
    rw [card,← count_nodes]
    exact (show 0 < (rows h.L h.j h.f i).card by rw [h.layered.length i hi]; exact h.len).trans_le
      (card_le_card (h.layered.inside i hi))
  obtain ⟨v,hv⟩ := card_pos.mp large
  let f := fun x : Node => if hx : x ∈ S then (⟨loc x,mem_image_of_mem loc hx⟩ : K) else ⟨v,hv⟩
  have placedF : ∀ x ∈ S, (f x).val = loc x := fun x hx => by simp [f,hx]
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    exact draw.inj hx hy ((placedF x hx).symm.trans
      ((congrArg Subtype.val eq).trans (placedF y hy)))
  let a := fun x y : K => compressed E h.ψ K x.val y.val
  have conn : ∀ u v : K, Reach a u v := by
    intro u z
    apply Domain.reaches u z (a := compressed E h.ψ K) (fun _ _ => Iff.rfl)
      (fun x y e => ((suppression E h.ψ K 0).ends x y e).2)
    obtain ⟨x,hx,ex⟩ := mem_image.mp u.property
    obtain ⟨y,hy,ey⟩ := mem_image.mp z.property
    rw [← ex,← ey]
    exact ((draw.originals (Subset.refl _) layers unit x hx).turn undirected).trans
      (draw.originals (Subset.refl _) layers unit y hy)
  obtain ⟨W,_,pos,paths⟩ := paired (paths := walks h.L h.j h.f)
    draw (Subset.refl _) h.layered.inside h.routes
  let w := fun u v : K => tariff W u.val v.val
  have wp : ∀ u v, a u v → 0 < w u v := fun _ _ => tariff_positive E h.ψ K pos _ _
  obtain ⟨d,hd,T,ht,_⟩ := tie_break wp (fun _ _ => tariff_symm W _ _) conn
  refine ⟨C,K,f,a,d,T,card,inj,⟨fun _ _ => undirected _ _,hd.sym,hd.pos,ht⟩,?_⟩
  intro j hj
  obtain ⟨s,t,hp,_⟩ := paths j hj
  have eq : ((walks h.L h.j h.f j).map f).map Subtype.val =
      (walks h.L h.j h.f j).map loc := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => placedF x (h.layered.inside j hj (List.mem_toFinset.mpr hx))
  obtain ⟨x,y,hu⟩ := Domain.included (b := a) (fun _ _ => Iff.rfl) hp eq
  exact geodesic hd.pos (hd.keep hu)

end PathDiscrepancy.Grid
