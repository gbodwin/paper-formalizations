import Spanning.Cap

namespace Spanning.Color
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {D C : ℕ}

noncomputable def badCenters (G : Graph V) (D C : ℕ) :=
  let n := Fintype.card V
  let L := Nat.clog 2 n
  let s := 100*C*L
  unclustered G univ D s ∪ many V (range D) (range (D-s)) (limit n s D + 25*L)

theorem centers_ok (G : Graph V) (hn : 1 < Fintype.card V)
    (dp : 0 < D) (cp : 0 < C) (lower : ∀ v, D ≤ C*(hood G v).card) :
    2^(25*Nat.clog 2 (Fintype.card V)) * (badCenters G D C).card ≤
      (Fintype.card V+1) * (words V (range D)).card := by
  let L := Nat.clog 2 (Fintype.card V)
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have sp : 0 < 100*C*L := Nat.mul_pos (Nat.mul_pos (by decide) cp) lp
  unfold badCenters
  dsimp only
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  exact Nat.add_le_add (claim_4_1 G D C hn lower)
    (center_tail dp sp (enough_limit _ _ dp) (25*L))

theorem center_supply {G : Graph V} {w : V → ℕ} (hw : w ∈ words V (range D))
    (ok : w ∉ badCenters G D C) :
    let n := Fintype.card V
    let L := Nat.clog 2 n
    let s := 100*C*L
    let F := range (D-s)
    (∀ v, label G F w v ∈ chosen F w) ∧
      (chosen F w).card ≤ limit n s D + 25*L := by
  intro n L s F
  constructor
  · apply label_mem
    intro v h
    exact ok (mem_union_left _ (mem_filter.mpr ⟨hw,v,mem_univ _,h⟩))
  · apply le_of_not_gt
    intro b
    exact ok (mem_union_right _ (mem_filter.mpr ⟨hw,b.le⟩))

end Spanning.Color
