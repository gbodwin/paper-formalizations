import Spanning.ScaleArith
import Spanning.BucketReady

namespace Spanning.Multi
open Finset Color
variable {n δ l r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {z : Choices n}

theorem amount_bound (leg : z ∈ space G l r j) (ok : z ∉ bad G m l r j)
    (jp : 0 < j) (le : l ≤ n) :
    l*(chosen (excluded l j) z.1).card ≤ 10*n*j := by
  apply chosen_size jp le
  apply le_of_not_gt
  intro gt
  exact (trials_safe leg ok).1 (mem_union_right _ (mem_filter.mpr ⟨(mem_product.mp leg).1,gt.le⟩))

def power (m : Mode) (δ : ℕ) :=
  match m with
  | .three => δ
  | .five => δ^2

def budget (m : Mode) (n δ r j : ℕ) :=
  match m with
  | .three => (r*δ)*n + 20*n^2*j*r + 10*n^2*j*δ
  | .five => (r*δ^2)*n + 400*n^2*j^2*r + 200*n^2*j^2*δ

theorem scale_size (s : Simple G) (leg : z ∈ space G l r j) (ok : z ∉ bad G m l r j)
    (jp : 0 < j) (le : l ≤ n) (lo : δ ≤ 2*l) :
    (r * power m δ)*((bucket G m l r j z).output l).card ≤ budget m n δ r j := by
  have c := amount_bound leg ok jp le
  have h := one_size s leg ok
  cases m with
  | three =>
    simp only [boxes,card_product,card_univ,Fintype.card_fin] at h
    exact three_scale lo c h
  | five =>
    simp only [boxes,card_product] at h
    exact five_scale lo c h

end Spanning.Multi
