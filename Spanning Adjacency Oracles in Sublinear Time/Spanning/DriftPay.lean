import Spanning.DriftLaw

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ} {G H K : Graph (Vertex n)} {x : Choice n}
  {q : Vertex n → ℕ} {v w : Vertex n}

theorem chosen_link (m : w ∈ x v) : Reach (unionRows x) v w := by
  have a : key v w ∈ unionRows x :=
    mem_biUnion.mpr ⟨v,mem_univ _,mem_image_of_mem _ m⟩
  rcases le_total v w with e|e
  · exact Reach.edge (by simpa [key,min_eq_left e,max_eq_right e] using a)
  · exact Reach.symm (Reach.edge (by simpa [key,min_eq_right e,max_eq_left e] using a))

theorem sub_take (x : Choice n) (v w : Vertex n) :
    unionRows x ⊆ unionRows (take x v w) := by
  intro e m
  obtain ⟨u,hu,a⟩ := mem_biUnion.mp m
  refine mem_biUnion.mpr ⟨u,hu,image_mono (key u) ?_ a⟩
  by_cases b : u = v
  · subst u
    simp [take]
  · simp [take,b]

theorem remain (G : Graph (Vertex n)) (x : Choice n) (v : Vertex n) :
    bad G (unionRows x) v ⊆ fresh G x v := by
  intro w hw
  obtain ⟨m,_,p⟩ := mem_filter.mp hw
  exact mem_sdiff.mpr ⟨m,fun h => p (chosen_link h)⟩

noncomputable def fee (G H : Graph (Vertex n)) (q : Vertex n → ℕ) :=
  ∑ u, q u * (bad G H u).card

theorem fee_mono (G : Graph (Vertex n)) (q : Vertex n → ℕ) (h : H ⊆ K) :
    fee G K q ≤ fee G H q := by
  apply sum_le_sum
  intro u _
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨m,p,z⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨m,p,fun b => z (b.mono h)⟩

theorem fee_step (G H : Graph (Vertex n)) (q : Vertex n → ℕ) (v : Vertex n) :
    fee G H (step q v) = fee G H q + (bad G H v).card := by
  unfold fee
  rw [← add_sum_erase _ _ (mem_univ v),← add_sum_erase _ (fun u => q u * _) (mem_univ v)]
  have e : (∑ u ∈ univ.erase v, step q v u * (bad G H u).card) =
      ∑ u ∈ univ.erase v, q u * (bad G H u).card :=
    sum_congr rfl fun i hi => by rw [step,Function.update_of_ne (mem_erase.mp hi).1]
  rw [e,step,Function.update_self]
  ring

noncomputable def energy (G : Graph (Vertex n)) (q : Vertex n → ℕ) (x : Choice n) :=
  pot G (unionRows x) + fee G (unionRows x) q

theorem one_draw (G : Graph (Vertex n)) (x : Choice n) (q : Vertex n → ℕ)
    (v : Vertex n) :
    (∑ w ∈ fresh G x v, energy G (step q v) (take x v w)) ≤
      (fresh G x v).card * energy G q x := by
  let B := bad G (unionRows x) v
  let D := fresh G x v
  have b : B ⊆ D := remain ..
  have a (w : Vertex n) : energy G (step q v) (take x v w) +
      (if w ∈ B then D.card else 0) ≤ energy G (step q v) x := by
    have h := sub_take x v w
    unfold energy
    have p := fee_mono G (step q v) h
    split
    · rename_i m
      obtain ⟨_,le,z⟩ := mem_filter.mp m
      have r : Reach (unionRows (take x v w)) v w := chosen_link (by simp [take])
      have e : D.card ≤ (nb G v).card := card_le_card sdiff_subset
      exact (add_right_comm ..).le.trans (Nat.add_le_add
        ((Nat.add_le_add_left e _).trans (loss h z r le)) p)
    · rw [add_zero]
      exact Nat.add_le_add (anti G h) p
  have t := sum_le_sum (s := D) fun w _ => a w
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr b,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at t
  have z : energy G (step q v) x = energy G q x + B.card := by
    unfold energy
    rw [fee_step,← add_assoc]
  rw [z,mul_add,mul_comm D.card B.card] at t
  exact Nat.le_of_add_le_add_right t

end Spanning.Out.Drift
