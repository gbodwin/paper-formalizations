import OnlineReachabilityPreservers.ProfileSplit
import OnlineReachabilityPreservers.ProfileGrid

/-! A sufficient gap over the sum of two smaller maxima, without
proportional budgets or divisibility requirements. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t M k X Y : ℕ} {half : Bool}

theorem Parts.split {paths : Fin P → List (Fin N)} (s : Parts paths t M)
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (hn : 0 < N) (hp : 0 < P) (nx : n ≤ N) (px : p ≤ P)
    (nl : N ≤ t*n) (nr : N ≤ t*(N-n)) (pl : P ≤ t*p) (pr : P ≤ t*(P-p))
    (left : Bound half k n p X) (right : Bound half k (N-n) (P-p) Y) :
    t*M ≤ t*(X+Y)+3*M := by
  obtain ⟨A,ra,B,rb,an,bn,rm⟩ := trim_both s.R Prod.snd hn nx s.vc nl nr
  obtain ⟨U,vu,W,vw,up,wp,vm⟩ := trim_both s.V Prod.fst hp px s.rc pl pr
  have l : A.card+U.card ≤ X := by
    apply bounded A U (ra.trans s.rs) (vu.trans s.vs) _ _ (s.dis.mono ra vu) ss ok left
    · have := card_le_card (image_mono Prod.fst ra)
      omega
    · have := card_le_card (image_mono Prod.snd vu)
      omega
  have r : B.card+W.card ≤ Y := by
    apply bounded B W (rb.trans s.rs) (vw.trans s.vs) _ _ (s.dis.mono rb vw) ss ok right
    · have := card_le_card (image_mono Prod.fst rb)
      omega
    · have := card_le_card (image_mono Prod.snd vw)
      omega
  have cap := Nat.mul_le_mul_left t (Nat.add_le_add l r)
  have mass := congrArg (t * ·) s.total
  simp only [mul_add] at rm vm cap mass ⊢
  have := s.loss
  have := s.total
  omega

theorem gain (paths : Fin P → List (Fin N))
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (hn : 0 < N) (hp : 0 < P) (nx : n ≤ N) (px : p ≤ P)
    (nl : N ≤ t*n) (nr : N ≤ t*(N-n)) (pl : P ≤ t*p) (pr : P ≤ t*(P-p))
    (left : Bound half k n p X) (right : Bound half k (N-n) (P-p) Y)
    (gap : t*(X+Y)+3*(∑ a, (paths a).length) < t*∑ a, (paths a).length) :
    Clean half k N P (∑ a, (paths a).length) t := by
  have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt gap)
  have pt := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt gap)
  have z : Clean half k N P (∑ a, (paths a).length) t ∨
      Nonempty (Parts paths t (∑ a, (paths a).length)) := alternative paths ss ok pos pt
  rcases z with clean | other
  · exact clean
  · obtain ⟨s⟩ := other
    exact (gap.not_ge (s.split ss ok hn hp nx px nl nr pl pr left right)).elim

theorem gain_distinct (paths : Fin P → List (Fin N))
    (inj : Function.Injective paths) (ne : ∀ i, paths i ≠ [])
    (ss : ∀ a, (paths a).Nodup) (two : 2 ≤ k) (ok : localOrderAdmissible half k paths)
    (hn : 0 < N) (hp : 0 < P) (dense : N ≤ ∑ a, (paths a).length)
    (nx : n ≤ N) (px : p ≤ P)
    (nl : N ≤ t*n) (nr : N ≤ t*(N-n)) (pl : P ≤ t*p) (pr : P ≤ t*(P-p))
    (left : Bound half k n p X) (right : Bound half k (N-n) (P-p) Y)
    (gap : t*(X+Y)+3*(∑ a, (paths a).length) < t*∑ a, (paths a).length) :
    let M := ∑ a, (paths a).length
    ∃ v ≤ N, ∃ q ≤ P, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      M ≤ 18*loss t*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half:=half)
    (retention:=loss t) paths inj ne ss ok two hn hp dense
    (fun _ => gain paths ss ok hn hp nx px nl nr pl pr left right gap)

end OnlineReachabilityPreservers.Profile
