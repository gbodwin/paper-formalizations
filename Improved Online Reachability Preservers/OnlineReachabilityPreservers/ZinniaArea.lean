import OnlineReachabilityPreservers.ZinniaRectangle

/-! Total interval length times the number of destinations, without incidence-disjointness of the triangles. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def area (t : Corner rows) := span t * (exits t).card

theorem weighted {L : Type} [Fintype L] (f : L → Corner rows)
    (distinct : Function.Injective fun q => ((f q).i,(f q).y))
    (ss : ∀ i, (rows i).Nodup) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (w : Weight n)
    (rich : ∀ q, ∀ e ∈ starts (f q) ×ˢ exits (f q),
      0 < w e) :
    (∑ q, area (f q)) ≤ bill rows w := by
  let g := fun q => ((f q).i,(f q).y)
  have step := sum_le_sum (s := univ) fun q _ =>
    rectangle (f q) (ss _) one free w (rich q)
  refine step.trans (le_trans ?_ (total one free w))
  refine le_trans ?_ (sum_le_sum_of_subset (f := load rows w) (subset_univ (univ.image g)))
  rw [sum_image distinct.injOn]

theorem area_bound {L : Type} [Fintype L] (f : L → Corner rows)
    (distinct : Function.Injective fun q => ((f q).i,(f q).y))
    (ss : ∀ i, (rows i).Nodup) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    (∑ q, area (f q)) ≤ (gaps rows).card := by
  simpa [bill,mul_comm] using weighted f distinct ss one free (fun _ => 1)
    (fun _ _ _ => (by decide))

theorem local_bound {L : Type} [Fintype L] (f : L → Corner rows)
    (distinct : Function.Injective fun q => ((f q).i,(f q).y))
    (ss : ∀ i, (rows i).Nodup) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (S : Finset (Ends n)) (sub : ∀ q, starts (f q) ×ˢ exits (f q) ⊆ S) :
    (∑ q, area (f q)) ≤ (gaps rows ∩ S).card := by
  have fit := weighted f distinct ss one free (fun e => if e ∈ S then 1 else 0)
    (fun q e m => by simp [sub q m])
  unfold bill at fit
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at fit
  have eq : (gaps rows).filter (· ∈ S) = gaps rows ∩ S := by ext; simp
  exact eq ▸ fit

end OnlineReachabilityPreservers.Zinnia
