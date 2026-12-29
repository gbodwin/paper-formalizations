import Detail.Double
import Consequences.Tight
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace Consequences
noncomputable section
variable {V S : Type} {k D : ℕ} {G : SimpleGraph V}

theorem leaf_lift {f : S → V} {x y : S} {e : Sym2 V}
    (ne : x ≠ y) (he : Requires G (f x) (f y) e) (i : Fin 2) :
    let A := Leaves.graph G f
    let q := Detail.pair A ((Sum.inr x,Sum.inr y),i)
    (Double.graph A).Reachable q.1 q.2 ∧
      (Double.graph A).dist q.1 q.2 = G.dist (f x) (f y) + 2 := by
  intro A q
  obtain ⟨req,eq⟩ := Leaves.required ne he
  have reach : (Double.graph A).Reachable q.1 q.2 := (Detail.both req i).1
  refine ⟨reach,le_antisymm ?_ ?_⟩
  · obtain ⟨p,hp⟩ := Double.lift req.1
    have endpt : Detail.swapHom A i (Sum.inr y,0) = (Sum.inr y,i) := by
      change Detail.twist i _ = _
      simp [Detail.twist]
      split <;> simp [Detail.other] <;> omega
    have up := dist_le (p.map (Detail.swapHom A i))
    rw [Walk.length_map,hp,eq,endpt] at up
    exact up
  · obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
    have low := dist_le (p.map (Double.forget A))
    rw [Walk.length_map,hp] at low
    change A.dist q.1.1 q.2.1 ≤ _ at low
    have fst : q.1.1 = Sum.inr x := Detail.pair_fst A ((Sum.inr x,Sum.inr y),i)
    rw [fst] at low
    rw [← eq]
    exact low

theorem long_product {W : Type} {A : SimpleGraph W} {T : Finset W}
    (hk : 0 < k) (u v : Fin k → T)
    (hr : ∀ i, A.Reachable (vec u i) (vec v i))
    (hd : ∀ i, D+2 ≤ A.dist (vec u i) (vec v i)) :
    (graph A T k).Reachable (first hk u) (last hk v) ∧
      (k-1)*k + k*(D+2) ≤ (graph A T k).dist (first hk u) (last hk v) ∧
      D < (graph A T k).dist (first hk u) (last hk v) := by
  obtain ⟨w,_⟩ := canonical hk u v hr
  have bound : k*(D+2) ≤ (lay T k).cost A (first hk u) (last hk v) := by
    have h := sum_le_sum (s := univ) fun i _ => hd i
    simpa [Layout.cost,first,last,lay,port,vec] using h
  rw [exact_distance hk u v hr]
  have p := Nat.le_mul_of_pos_left (D+2) hk
  exact ⟨w.reachable, Nat.add_le_add_left bound _,by omega⟩

theorem naive {T : Finset V} (hk : 0 < k) :
    ((univ.image (first hk (T := T))) ×ˢ (univ.image (last hk (T := T)))).card =
      T.card^(2*k) := by
  have a : Function.Injective (first hk (T := T)) := ports_inj _
  have b : Function.Injective (last hk (T := T)) := ports_inj _
  rw [card_product,card_image_of_injective _ a,card_image_of_injective _ b,two_mul,pow_add]
  simp
end
end Consequences
