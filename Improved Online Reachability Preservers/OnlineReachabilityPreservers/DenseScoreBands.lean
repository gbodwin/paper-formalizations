import OnlineReachabilityPreservers.DenseScoreBox
import OnlineReachabilityPreservers.FixedVertexFrozen
import OnlineReachabilityPreservers.DiagonalGrowth

/-! A positive density of dyadic scales admitting original-average rectangles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k r j H : ℕ} {half : Bool}

/-- Mark scale j if a pair in the outer half of the square
supports a rectangle of literal maxima with distinct witnesses.
Each pair in it uses its own original mass for the four caps. -/
def DenseFrozenScale (half : Bool) (k r j : ℕ) : Prop :=
  ∃ n ≤ 2^j, ∃ p ≤ 2^j, r ≤ n ∧ r ≤ p ∧ 2^j < 2*max n p ∧
    ∀ N P : ℕ, 257*n ≤ 256*N → 128*N ≤ 129*n → p ≤ P → 128*P ≤ 129*p →
      LiteralFrozenAt half k N P (r*2^j)

open Classical in
noncomputable def denseFrozenScales (half : Bool) (k r j : ℕ) : Finset ℕ :=
  (range (j+1)).filter (DenseFrozenScale half k r)

private theorem transfer_bound {a b M B : ℕ} (pn : 0 < n) (pp : 0 < p)
    (cmp : M^10*(n*p)^3 ≤ H^10*(a*b)^3)
    (bound : H^20 ≤ B*(n*p)^6) : M^20 ≤ B*(a*b)^6 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (n*p)^6 by positivity)
  calc
    _ = (M^10*(n*p)^3)^2 := by ring
    _ ≤ (H^10*(a*b)^3)^2 := Nat.pow_le_pow_left cmp _
    _ = H^20*(a*b)^6 := by ring
    _ ≤ B*(n*p)^6*(a*b)^6 := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

private theorem scale_shrink {a b M B : ℕ} (fit : 512*a ≤ 257*n) (rows : 512*b ≤ 257*p)
    (part : H ≤ 4*M) (bound : M^20 ≤ B*(a*b)^6) :
    H^20 ≤ 2^29*B*(n*p)^6 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 512^12 by positivity)
  calc
    _ ≤ 512^12*(4*M)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left part _)
    _ = (512^12*4^20)*M^20 := by ring
    _ ≤ (512^12*4^20)*(B*(a*b)^6) := Nat.mul_le_mul_left _ bound
    _ = (4^20*B)*((512*a)*(512*b))^6 := by ring
    _ ≤ (4^20*B)*((257*n)*(257*p))^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul fit rows) _)
    _ = (4^20*257^12)*(B*(n*p)^6) := by ring
    _ ≤ (512^12*2^29)*(B*(n*p)^6) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

private theorem scale_small (cube : H^3 ≤ 1024*(n*p)^2) (low : H ≤ r*2^j) (g : ℕ) :
    H^20 ≤ 2^(30+11*j+18*g)*r^11*(n*p)^6 := by
  calc
    _ = (H^3)^3*H^11 := by ring
    _ ≤ (1024*(n*p)^2)^3*(r*2^j)^11 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left cube _) (Nat.pow_le_pow_left low _)
    _ = 2^(30+11*j)*r^11*(n*p)^6 := by rw [pow_add,mul_comm 11 j,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))


private theorem scale_record (three : 3 ≤ k) (hr : 512 ≤ r)
    (hn : n ≤ 2^j) (hp : p ≤ 2^j) (pn : 0 < n) (pp : 0 < p)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths)
    (record : DenseScoreRecord half k n p (∑ i, (paths i).length))
    (high : r*2^j < ∑ i, (paths i).length) :
    r ≤ n ∧ r ≤ p ∧ (2^j < 2*max n p → DenseFrozenScale half k r j) := by
  let M := ∑ i, (paths i).length
  have left : 512*n ≤ M := (Nat.mul_le_mul hr hn).trans high.le
  have right : 512*p ≤ M := (Nat.mul_le_mul hr hp).trans high.le
  have cap : M ≤ p*n := calc
    _ ≤ ∑ _i : Fin p, n := sum_le_sum fun i _ => by
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (paths i).toFinset
    _ = _ := by simp
  have vn := Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_left r hp).trans high.le).trans (cap.trans_eq (mul_comm p n))) pp
  have rp := Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_left r hn).trans high.le).trans cap) pn
  refine ⟨vn,rp,fun edge => ⟨n,hn,p,hp,vn,rp,edge,?_⟩⟩
  intro N P reserve fit lo rows
  obtain ⟨dist,ne,_⟩ := dense_score_frozen (by omega) pn pp paths ss ok
    (show 32*(n+p) ≤ M by omega) record
  obtain ⟨out,inj,valid,legal,top,bound,rest⟩ :=
    near_literal_record three pn pp paths dist (fun i => ⟨ne i,ss i⟩) ok rfl record
      (show 256*n ≤ M by omega) (show 256*p ≤ M by omega) reserve fit lo rows
  exact ⟨out,inj,valid,legal,top,high.le.trans bound,rest⟩


private theorem scale_step (half : Bool) (k r j : ℕ) :
    let g := (denseFrozenScales half k r j).card
    let G := (denseFrozenScales half k r (j+1)).card
    g ≤ G ∧ (DenseFrozenScale half k r (j+1) → g+1 ≤ G) := by
  classical
  dsimp only [denseFrozenScales]
  rw [@range_add_one (j+1)]
  by_cases h : DenseFrozenScale half k r (j+1)
  · simp only [filter_insert,h,↓reduceIte,card_insert_of_notMem (show j+1 ∉ (range (j+1)).filter (DenseFrozenScale half k r) by simp)]
    exact ⟨by omega,fun _ => le_rfl⟩
  simp only [filter_insert,h,↓reduceIte]
  exact ⟨le_rfl,fun e => e.elim⟩

/-- A score above the linear regime can grow faster than the cubic
estimate at the threshold only by accumulating successful scales. -/
theorem dense_frozen_score_bound (three : 3 ≤ k) (hr : 512 ≤ r)
    (hn : n ≤ 2^j) (hp : p ≤ 2^j) (pn : 0 < n) (pp : 0 < p)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible half k rows) (rich : 8*(n+p) < ∑ i, (rows i).length) :
    (∑ i, (rows i).length)^20 ≤
      2^(30+11*j+18*(denseFrozenScales half k r j).card)*r^11*(n*p)^6 := by
  induction j using Nat.strong_induction_on generalizing n p with
  | h j ih =>
    obtain ⟨v,hv,q,hq,pv,pq,paths,simple,legal,_,above,record,cmp⟩ :=
      dense_selection half hn hp pn pp rows ss ok rich
    apply transfer_bound pv pq cmp
    by_cases low : (∑ i, (paths i).length) ≤ r*2^j
    · have free : HalfBridgeFree (SourceAudit.BeforeIn paths) k := by
        cases half
        · exact (show BridgeFree (SourceAudit.BeforeIn paths) k from legal).halfFree
        · exact legal
      exact scale_small ((half_three_mass_cubic_or_linear paths simple free three).resolve_left
        above.not_ge) low _
    have high := Nat.lt_of_not_ge low
    obtain ⟨lv,lq,mark⟩ := scale_record three hr hv hq pv pq paths simple legal record high
    cases j with
    | zero => simp at hv; omega
    | succ j =>
      obtain ⟨mono,extra⟩ := scale_step half k r j
      rw [pow_succ] at hv hq high mark
      by_cases inner : max v q ≤ 2^j
      · obtain ⟨vx,qx⟩ := max_le_iff.mp inner
        exact (ih j (by omega) vx qx pv pq paths simple legal above).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by decide) (by omega))))
      have step := extra (mark (by omega))
      let a := (v+1)/2
      let b := (q+1)/2
      have pa : 0 < a := by unfold a; omega
      have pb : 0 < b := by unfold b; omega
      obtain ⟨part,ps,po,top,_,_⟩ := localOrderExtremal_isDense a b k half pa pb
      have cut := scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2)
        top (show v ≤ 2*a by unfold a; omega) (show q ≤ 2*b by unfold b; omega)
        paths simple legal
      have ha : a ≤ 2^j := by unfold a; omega
      have hb : b ≤ 2^j := by unfold b; omega
      have big : 8*(a+b) < ∑ i, (part i).length := by
        have := Nat.mul_le_mul_right (2^j*2) hr
        omega
      have prev := ih j (by omega) ha hb pa pb part ps po big
      have bound := scale_shrink (show 512*a ≤ 257*v by unfold a; omega)
        (show 512*b ≤ 257*q by unfold b; omega) cut prev
      rw [← mul_assoc,← pow_add] at bound
      exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega))))


set_option exponentiation.threshold 300 in
private theorem scale_count {t g : ℕ} (fit : r ≤ 2^t)
    (lower : ((2^j)^4*(2^j)^3)^2 ≤ 8^12*H^12)
    (upper : H^20 ≤ 2^(30+11*j+18*g)*r^11*(2^j*2^j)^6) :
    j ≤ 270+33*t+54*g := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^j)^69 by positivity)
  calc
    _ = (((2^j)^4*(2^j)^3)^2)^5 := by ring
    _ ≤ (8^12*H^12)^5 := Nat.pow_le_pow_left lower _
    _ = 8^60*(H^20)^3 := by ring
    _ ≤ 8^60*(2^(30+11*j+18*g)*r^11*(2^j*2^j)^6)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
    _ = (2^(270+54*g)*(2^j)^69)*r^33 := by
      simp only [pow_add,mul_comm 11 j,mul_comm 18 g,mul_comm 54 g,pow_mul]
      ring
    _ ≤ (2^(270+54*g)*(2^j)^69)*(2^t)^33 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
    _ = _ := by simp only [pow_add,mul_comm 33 t,pow_mul]; ring

/-- For either mode and every cutoff at least three, at least
(j - 270 - 33 t)/54 dyadic scales through j admit whole rectangles
at mass threshold r times the scale. This does not prescribe the
two budgets or the aspect ratio. -/
theorem dense_frozen_many_scales {t : ℕ} (half : Bool) (three : 3 ≤ k)
    (hr : 512 ≤ r) (fit : r ≤ 2^t) (j : ℕ) :
    j ≤ 270+33*t+54*(denseFrozenScales half k r j).card := by
  by_cases small : j ≤ 100
  · omega
  have big : 2^46*(2^j)^3*40^9 ≤ (2^j)^4 := calc
    _ = (2^46*40^9)*(2^j)^3 := by ring
    _ ≤ 2^j*(2^j)^3 := Nat.mul_le_mul_right _
      ((by decide : 2^46*40^9 ≤ 2^100).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by ring
  have pos : 0 < 2^j := by positivity
  obtain ⟨rows,ss,free,rich,lower⟩ := fixed_vertex_seed pos le_rfl (le_refl 40) big k
  have ok : localOrderAdmissible half k rows := by
    cases half
    · exact free
    · exact free.halfFree
  exact scale_count fit lower (dense_frozen_score_bound three hr le_rfl le_rfl pos pos rows ss ok rich)

end OnlineReachabilityPreservers
