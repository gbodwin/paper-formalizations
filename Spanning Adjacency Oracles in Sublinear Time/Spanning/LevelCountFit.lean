import Spanning.TotalWidth
import Spanning.LevelWordCount

namespace Spanning.Levels
open Memory.Bounds Memory.Register
variable {n A B : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorSemiring K] {ρ : K}

theorem all_word_counts (ok : Encodes ρ n A B) (hn : 2 ≤ n) (I : Input n) (v : Vertex n) :
    let L := Nat.clog 2 n
    let j := L*100
    (wordCount (enc L A) (enc L B) (enc L j) (enc L (I.degree v))).val =
      amount I ρ j v := by
  intro L j
  have a : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have l : L ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have jpos : 0 < j := Nat.mul_pos (Nat.clog_pos (by decide) hn) (by decide)
  have d := (I.degree_small v).le.trans a
  have df := smaller (Total.twice_fits L) (d.trans (Nat.le_add_right ..))
  have jf : Fits L j := by
    apply smaller (fits_pow (by decide : 1 ≤ 8))
    rw [pow_one]
    unfold j
    omega
  have f := fits_numerator ok I v
  have bf : Fits L B := smaller f (ok.2.1.trans (Nat.le_add_left ..))
  rw [word_count ok.1 jpos df jf bf f]
  exact ok.2.2.2 _ (I.degree_small v).le

end Spanning.Levels
