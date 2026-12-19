import OnlineReachabilityPreservers.ShoreRobustObstruction

/-! Repeatedly keep only robust positions. Every marked comparison
supporting the next arms must use positions surviving the preceding
round, including comparisons on the auxiliary paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
variable {n p g b q h r : ℕ} {paths src rows : Family n p}

open scoped Classical in
noncomputable def peel (src rows : Family n p) (W g q h : ℕ) : Family n p :=
  fun i => (rows i).filter fun x => decide (Robust src rows W g q h i x)

theorem peel_mem {W : ℕ} {i : Fin p} {x : Fin n} :
    x ∈ peel src rows W g q h i ↔ x ∈ rows i ∧ Robust src rows W g q h i x := by
  simp [peel]

theorem mass_peel (nd : ∀ i, (rows i).Nodup) (W g q h : ℕ) :
    mass (peel src rows W g q h) = robustMass src rows W g q h := by
  classical
  refine sum_congr rfl fun i _ => ?_
  have sub : (peel src rows W g q h i).Sublist (rows i) := List.filter_sublist
  rw [← List.toFinset_card_of_nodup (sub.nodup (nd i))]
  congr 1
  ext
  simp [peel_mem]

noncomputable def layer (src rows : Family n p) (W g q h : ℕ) : ℕ → Family n p
  | 0 => rows
  | d+1 => peel src (layer src rows W g q h d) W g q h

theorem layer_sub (src rows : Family n p) (W g q h d : ℕ) (i : Fin p) :
    (layer src rows W g q h d i).Sublist (rows i) := by
  induction d with
  | zero => exact List.Sublist.refl _
  | succ d ih => exact List.Sublist.trans List.filter_sublist ih

/-- Every round loses strictly less than one r-th of the input mass
when r is positive. The marking and the bin width are arbitrary. -/
theorem Forced.layers (forced : Forced paths b q h r) (ss : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (src i).Sublist (paths i)) (one : Unique src)
    (part : ∀ i, (rows i).Sublist (src i)) (pg : 0 < g)
    (labels : BinLabels src rows (mass paths/p) g b) (d : ℕ) :
    r * mass rows ≤ d * mass paths + r * mass (layer src rows (mass paths/p) g q h d) := by
  induction d with
  | zero => simp [layer]
  | succ d ih =>
    let mid := layer src rows (mass paths/p) g q h d
    have incl i : (mid i).Sublist (rows i) := layer_sub ..
    have nd i := (((incl i).trans (part i)).trans (sub i)).nodup (ss i)
    obtain ⟨c,good⟩ := labels
    have past := forced src mid sub one (fun i => (incl i).trans (part i)) g pg
      ⟨c,fun i x hx y hy => good i x ((incl i).subset hx) y ((incl i).subset hy)⟩
    rw [← mass_peel nd] at past
    rw [layer,Nat.succ_mul]
    exact ih.trans (by rw [add_assoc];exact Nat.add_le_add_left past.le _)

theorem layers_obstruction (pg : 0 < g) (pq : 0 < q) (h d C : ℕ)
    (no : ¬ ∃ L, Literal 6 L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ paths : Family n p, LiteralHalf 6 paths ∧
      HalfMaximum n p 6 (mass paths) ∧ ¬ Flat n p 6 (mass paths) C ∧
      ∃ src : Family n p, (∀ i, (src i).Sublist (paths i)) ∧ Unique src ∧
        mass paths ≤ 2*mass src ∧
        mass paths < 4 * mass (layer src src (mass paths/p) g q h d) := by
  let r := 4*(d+1)
  obtain ⟨n,p,hn,hp,paths,lit,top,hard,fail⟩ := RowBand.obstruction
    (by decide : 6 ≤ 6) (by decide) (by decide : 0 < 1) 1
    (max C (Crest.fee (robustCost g q h r))) no
  have ss i := (lit.2.1 i).2
  have long : p ≤ mass paths := by have := hard.1.1; omega
  have forced := forced_of_failure ss lit.2.2 hp long pg pq (h:=h) (r:=r)
    (fun easy => fail (easy.weaken (le_max_right ..)))
  obtain ⟨src,sub,one,_,_,share⟩ := prune_ordered_indices ss (by decide : 3 ≤ 6) lit.2.2
  have half : mass paths ≤ 2*mass src := by unfold mass; exact_mod_cast share
  have high := forced.layers ss sub one (fun _ => List.Sublist.refl _)
    pg (BinLabels.all _ _ _ pg) d
  refine ⟨n,p,hn,hp,paths,lit,top,fun easy => fail (easy.weaken (le_max_left ..)),
    src,sub,one,half,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (d+1))
  have base := Nat.mul_le_mul_left (d+1) half
  unfold r at high
  nlinarith

end OnlineReachabilityPreservers.Shore
