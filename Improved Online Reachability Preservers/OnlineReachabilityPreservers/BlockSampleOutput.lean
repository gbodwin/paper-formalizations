import OnlineReachabilityPreservers.BlockSamplePieces

/-! Retention linear in the mean number of charged groups. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {J C : Type*} [LinearOrder J] [Fintype J] [Fintype C] [DecidableEq C]
  {n p W r k M : ℕ} {half : Bool}

def loss (half : Bool) (r : ℕ) :=
  (if half then 768000 else 16)*((8*r)*(4*8))

theorem sample_output (paths : J → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (key : J → C) (bad : J × Fin n → Finset C)
    (apart : ∀ a ∈ pieceIncidences paths univ, key a.1 ∉ bad a)
    (hr : 0<r) (few : 2*(∑ a ∈ pieceIncidences paths univ, (bad a).card) ≤ r*M)
    (room : Fintype.card J * W ≤ 3*M)
    (cap : ∀ j, (paths j).length ≤ W) (wide : M/p ≤ W)
    (total : (∑ i, (paths i).length) = M)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (mode : half = true → k = 6)
    (guard : ∀ S, localOrderAdmissible half k (masked paths key bad S)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ loss half r*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨S,B,low,cost,upper⟩ := sample_pieces paths ss key bad apart hr
    (by rw [total]; exact few) (W := W) (by rw [total]; exact room)
  rw [total] at low upper
  let kept (i : B) := masked paths key bad S i.val
  have sub (i : B) : (kept i).Sublist (paths i.val) := List.filter_sublist
  have nd (i) := (sub i).nodup (ss _)
  have width (i) := (sub i).length_le.trans (cap _)
  cases half
  · have free : BridgeFree (Before kept) k := by
      intro d small
      exact ⟨fun b => (guard S small).false
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ h => h))⟩
    exact full_capacity_trim kept nd free hn hp dense long wide (by decide : 0<8)
      cost width low upper
  obtain rfl := mode rfl
  have free : HalfBridgeFree (Before kept) 6 := by
    intro d small b early
    exact guard S small (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ h => h)) early
  exact halfSix_capacity_trim kept nd free hn hp dense long wide (by decide : 0<8)
    cost width low upper

end OnlineReachabilityPreservers.BlockSample
