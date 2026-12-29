import TokenProof.Build
open Finset SimpleGraph Amplification Amplification.Product Amplification.Partition
open scoped Classical
namespace TokenProof
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : Finset (V × V)} {k h : ℕ}

theorem from_input (hh : 0 < h) (hk : 0 < k) (essential : Essential G P)
    (ht : 0 < (terminals P).card) (hm : (terminals P).card ≤ 2*G.edgeFinset.card) :
    ∃ (u : ℕ) (W : Type) (_ : Fintype W) (H : SimpleGraph W) (A : Finset (W × W)),
      (terminals P).card ≤ 32*u ∧ u ≤ 16*(terminals P).card*h^2 ∧
      ProductBound H A (2*Fintype.card V) G.edgeFinset.card P.card u h k := by
  let T := terminals P
  have ex (e : G.edgeFinset) : ∃ p : P, Requires G p.val.1 p.val.2 e.val := by
    obtain ⟨p,hp,req⟩ := essential e.val (mem_edgeFinset.mp e.property)
    exact ⟨⟨p,hp⟩,req⟩
  choose f hf using ex
  obtain ⟨b,j,r,sz⟩ := sizes f T.card ht (by simpa only [Fintype.card_coe] using hm)
    (by simpa only [Fintype.card_coe] using (terminal_bounds P).1)
  let Q := Bin f b
  have nb : Nonempty (Fin b) := ⟨⟨0,sz.pos⟩⟩
  let l (q : Q) : T := ⟨q.1.val.1,mem_union_left _ (mem_image_of_mem _ q.1.property)⟩
  let d (q : Q) : T := ⟨q.1.val.2,mem_union_right _ (mem_image_of_mem _ q.1.property)⟩
  let endpoint (x : Q × Bool) : T × Fin 2 :=
    if x.2 then (d x.1,0) else (l x.1,(Double.tag G (d x.1).val (l x.1).val).2)
  let v (z : T × Fin 2) := (z.1.val,z.2)
  let edge : Q × Fin b ↪ Sym2 (V × Fin 2) := {
    toFun := fun x => Sym2.map (Double.tag G (d x.1).val) (unpack f b x).val
    inj' := by
      intro x y e
      have t := congrArg (Sym2.map Prod.fst) e
      simp only [Double.recover] at t
      exact unpack_inj f b (Subtype.ext t) }
  have owned (q : Q) (z : Fin b) : Requires (Double.graph G)
      (v (endpoint (q,false))) (v (endpoint (q,true))) (edge (q,z)) := by
    have t := hf (unpack f b (q,z))
    rw [owns f b q z] at t
    exact (Double.required t).1
  have y : Fintype.card (T × Fin 2) = T.card * 2 := by simp
  have tc : T.card ≤ 32*Fintype.card Q := by
    apply sz.wide.trans
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left r sz.jobs).trans
      ((Nat.le_add_right ..).trans sz.budget))
  have few : Fintype.card Q ≤ 4*P.card := by
    simpa only [Fintype.card_coe] using sz.enough.trans sz.few
  obtain ⟨u,W,inst,H,A,lo,hi,proof⟩ := build hh hk (by rw [y]; unfold T; omega)
    (Double.colored G) endpoint v edge owned ((Detail.twice G).2.trans (mul_comm ..)).le
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using sz.forced) few
  rw [y] at lo hi
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm (Fintype.card V)] at proof
  refine ⟨u,W,inst,H,A,?_,?_,proof⟩
  · change T.card ≤ 32*u
    omega
  · exact hi.trans_eq (by unfold T; ring)
end
end TokenProof
