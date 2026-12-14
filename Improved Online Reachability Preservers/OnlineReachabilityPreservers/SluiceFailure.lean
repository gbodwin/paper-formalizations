import OnlineReachabilityPreservers.SluiceCleaning

/-! An obstruction to failure of cleaning. Every affordable pair of
supports must admit a cheap cover by vertex stars, row stars and single edges. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset SharedBins
variable {n p k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def singles (rows : Fin p → List (Fin n)) (V : Finset (Fin n)) (I : Finset (Fin p))
    (X : Finset (Fin n)) (Y : Finset (Fin p)) :=
  (across (fun e : ↥(edges rows V I) => e.val.2) (fun e => e.val.1) Xᶜ Y).card

theorem cover (bad : ¬ Fits rows) (V : Finset (Fin n)) (I : Finset (Fin p))
    (pr : 0 < r) (pq : 0 < q) (vr : V.card*r ≤ n) (ir : I.card*q ≤ p) :
    let M := mass rows
    ∃ (X : Finset (Fin n)) (Y : Finset (Fin p)),
      4*(X.card*(r*(4*M/n)) + Y.card*(q*(4*M/p)) + singles rows V I X Y) ≤
        5*fee n p M (V.card*r) (I.card*q) := by
  let M := mass rows
  let b := r*(4*M/n)
  let a := q*(4*M/p)
  let C := fee n p M (V.card*r) (I.card*q)
  let H := 5*C/4+1
  have fail : ¬ Test rows V I b a H :=
    fun h => bad ⟨V,I,r,q,H,pr,pq,vr,ir,show 5*C < 4*H by unfold H; omega,h⟩
  unfold Test Cuts at fail
  push Not at fail
  obtain ⟨T,Y,cheap⟩ := fail
  refine ⟨Tᶜ,Y,?_⟩
  change 4*((Tᶜ).card*b + Y.card*a + singles rows V I Tᶜ Y) ≤ 5*C
  rw [singles,compl_compl]
  have eq : (Tᶜ).card*b + T.card*b = Fintype.card (Fin n)*b := by
    rw [← Nat.add_mul,card_compl_add_card]
  unfold H at cheap
  omega

theorem failure (ss : ∀ j, (rows j).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (bad : ¬ Result half n p k (mass rows)) (V : Finset (Fin n)) (I : Finset (Fin p))
    (pr : 0 < r) (pq : 0 < q) (vr : V.card*r ≤ n) (ir : I.card*q ≤ p) :
    let M := mass rows
    ∃ (X : Finset (Fin n)) (Y : Finset (Fin p)),
      4*(X.card*(r*(4*M/n)) + Y.card*(q*(4*M/p)) + singles rows V I X Y) ≤
        5*fee n p M (V.card*r) (I.card*q) :=
  cover (fun test => bad (indexed ss legal two hn hp dense long (fun _ => test))) V I pr pq vr ir

end OnlineReachabilityPreservers.Sluice
