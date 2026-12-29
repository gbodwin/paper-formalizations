import RefineRun

open Finset
namespace GraphRegularity.RefineRun
open GraphRegularity.Uniform
variable {V J : Type} [Fintype V] {n : ℕ} {A : Table V} {G : Graph V} {α : ℚ}
noncomputable def lift (A : Table V) : Mat V := fun p => (A p:ℝ)

theorem row_eq (hg : lift A = G.adj) (α : ℚ) (i : V) :
    ((row A α i).1 : ℝ) = observed G.adj α i := by
  rw [← hg]
  simp [row,observed,degree,lift,binary,addUp,load,Prod.fst_sum]

variable [DecidableEq J]

theorem num_eq (hg : lift A = G.adj) (f : V → J) (b : J × J) :
    ((numerator A f b).1:ℝ) = ∑ p ∈ cell f b, G.adj p := by
  rw [← hg,cell,sum_filter]
  simp only [numerator,addUp,Prod.fst_sum,Rat.cast_sum]
  apply sum_congr rfl
  intro p _
  change ((if (atCell f b p).1 then A p else 0 : ℚ):ℝ) = _
  rw [apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero]
  split <;> split
  · rfl
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mp (by assumption)))
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mpr (by assumption)))
  · rfl

theorem den_eq {d : V → ℚ} {u : V → ℝ} (hd : ∀ i, (d i:ℝ) = u i)
    (hu : ∀ i, 0 < u i) (f : V → J) (b : J × J) :
    ((denominator d f b).1:ℝ) = weight u f b := by
  rw [weight,cell,sum_filter]
  simp only [denominator,addUp,Prod.fst_sum,Rat.cast_sum]
  apply sum_congr rfl
  intro p _
  change ((if (atCell f b p).1 then d p.1 * d p.2 else 0 : ℚ):ℝ) = _
  rw [apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero,Rat.cast_mul,hd,hd,root_sq hu]
  split <;> split
  · rfl
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mp (by assumption)))
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mpr (by assumption)))
  · rfl

theorem residual_eq (hg : lift A = G.adj) (hp : 0 < α) (e : V ≃ Fin n)
    (f : V → J) :
    lift (residual e A α f).1 = G.adj - coarse G.adj (observed G.adj α) f := by
  let d := (tab e (row A α)).1
  let u := observed G.adj (α:ℝ)
  have hd (i) : (d i:ℝ) = u i := by unfold d; rw [tab_eq]; exact row_eq hg _ _
  have hu (i) : 0 < u i := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ => G.adj_nonneg _) (Rat.cast_pos.mpr hp)
  funext p
  let b := (f p.1,f p.2)
  change (((tab (pairs e) (entry A d f)).1 p):ℝ) = _
  rw [tab_eq]
  change ((A p - (d p.1 * d p.2) * ((numerator A f b).1 / (denominator d f b).1):ℚ):ℝ) = _
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_mul,Rat.cast_div,num_eq hg,den_eq hd hu,hd,hd]
  rw [show (A p:ℝ) = G.adj p from congrFun hg p]
  rfl

theorem masked_eq (e : V ≃ Fin n) (D : Table V) (f : V → J) (b : J × J) :
    lift (localQuery e D f b).1 = localMat (lift D) f b := by
  funext p
  unfold lift localQuery localMat
  rw [tab_eq]
  change ((if (atCell f b p).1 then D p else 0 : ℚ):ℝ) = _
  rw [apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero]
  split <;> split
  · rfl
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mp (by assumption)))
  · exact False.elim (‹_ → False› ((atCell_eq f b p).mpr (by assumption)))
  · rfl

theorem read_eq (D : Table V) (C : Cut V) :
    ((readCut D C).1:ℝ) = |rect (lift D) C| := by
  simp [readCut,unary,binary,load,keep,addUp,rect,lift,inside,Prod.fst_sum,apply_ite (fun x : ℚ => (x:ℝ))]

theorem readings (hg : lift A = G.adj) (hp : 0 < α) (e : V ≃ Fin n)
    (P : State V) [DecidableEq P.J] {b c : ℕ}
    (ha : ∀ p, Cost.Bits b (G.adj p)) (hc : Cost.Bits c (α:ℝ)) :
    let R := (residual e A α P.f).1
    let N := Cost.Block.matrix (Fintype.card V) b c
    (∀ p, Cost.Bits N (lift R p)) ∧
      ∀ k p, Cost.Bits N (lift (localQuery e R P.f k).1 p) := by
  intro D N
  have q := (Cost.Block.readings ha hc (Rat.cast_pos.mpr hp) P).2
  have r : lift D = err G α P := residual_eq hg hp e P.f
  constructor
  · rw [r]; exact q.1
  · intro k
    rw [masked_eq,r]; exact q.2 k

end GraphRegularity.RefineRun
