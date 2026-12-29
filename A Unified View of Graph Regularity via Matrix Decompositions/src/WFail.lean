import WPrefix
import WLChoose
namespace GraphRegularity.Machine.WL
open Cost Expr Algorithmic Learn Finset
variable {n b : ℕ} {A F : MatrixQ n} {z x : DistQ n}

def lossWord (hn : n ≤ b) (hz : Sized b z) (hx : Sized b x) :
    Bill (loss (weightsQ z) x) (n*rounding b 3) :=
  tab fun i => floorE (binary .div (.lit (x i)) (weightE z i)) ⟨⟨hx i,(weight_ok hn hz i).1⟩,le_rfl⟩

def certWidth (n b : ℕ) := readWidth n (b+b)+(b+b)
def failTicks (n b κ U : ℕ) :=
  n*(n*price b 1) + U + price (b+b) (sumOps n) + 2 +
  wordChooseCost n (8*κ) (certWidth n b) + n*rounding (b+chooseBits n (8*κ)) 3

def failWord (q : OracleQ n) (κ U : ℕ) (hn : n ≤ b) (ha : Sized b A)
    (hz : Sized b z) (hf : Sized b F) :
    Bill (failed A q (order n) κ z F).1 (failTicks n b κ U) := by
  let m := prodWord ha hf
  have hm : Sized (b+b) m.out := by
    rw [m.exactOut]
    intro p; rw [hadQ,Rat.cast_mul]; exact (ha p).mul (hf p)
  let v := readWord hm (q m.out)
  have h : Bits (certWidth n b) (mag v.out:ℝ) := by
    rw [mag_eq,v.exactOut,Rat.cast_abs]
    exact (read_bits hm _).abs.mono (Nat.le_add_right _ _)
  let a := wordChoose (8*κ) ord_nodup (hm.mono (Nat.le_add_left _ _)) h
  have ha' : Sized (b+chooseBits n (8*κ)) a.out := by
    rw [a.exactOut]; exact (choose_sized _ _ _ _).mono (Nat.le_add_left _ _)
  let f := lossWord (hn.trans (Nat.le_add_right _ _)) (hz.mono (Nat.le_add_right _ _)) ha'
  refine ⟨f.out,m.ticks + U + v.ticks + 2 + a.ticks + f.ticks,?_,?_⟩
  · rw [f.exactOut,a.exactOut,mag_eq,v.exactOut,m.exactOut]
    simp only [failed,store_eq,view_eq]
  · exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right m.within _) v.within) _) a.within)
      f.within

theorem fail_scores [NeZero n] (q : OracleQ n) (κ : ℕ) (hz : Prob (pack z)) :
    Scores n (failed A q (order n) κ z F).1 := by
  let M := hadQ A F
  let P := |read M (q M)|
  let d := (chooseQ (order n) M P (8*κ)).1
  have hd : Prob (pack d) := by
    unfold d
    rw [choose_basis _ _ _ _ (explicitComplete n)]
    exact Rule.choose_prob _ _ _ _
  intro i
  let r := ⌊d i / weightsQ z i⌋₊
  refine ⟨r,?_,by simp only [failed,store_eq,view_eq]; rfl⟩
  have pos := weights_pos hz i
  have he : (weightsQ z i:ℝ) = weights (pack z) i := congrFun (weights_eq z) i
  have hle : (r:ℝ) ≤ pack d i / weights (pack z) i := by
    rw [← he,pack,← Rat.cast_div]
    have nn : 0 ≤ d i / weightsQ z i := by
      apply div_nonneg
      · exact Rat.cast_nonneg.mp (hd.1 i)
      · exact Rat.cast_nonneg.mp (show 0 ≤ (weightsQ z i:ℝ) by rw [he]; exact pos.le)
    exact_mod_cast Nat.floor_le nn
  have on : pack d i ≤ 1 :=
    (single_le_sum (f := pack d) (fun j _ => hd.1 j) (mem_univ i)).trans_eq hd.2
  have g : (r:ℝ)*Learn.unif (Fin n) i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hz.1 i)) (Nat.cast_nonneg r)).trans
      (((le_div_iff₀ pos).mp hle).trans on)
  have pn : 0 < n := NeZero.pos n
  rw [Learn.unif,Fintype.card_fin,mul_one_div,div_le_iff₀ (by positivity),one_mul] at g
  exact_mod_cast g

end GraphRegularity.Machine.WL
