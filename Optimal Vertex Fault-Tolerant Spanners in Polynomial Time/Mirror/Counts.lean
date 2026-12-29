import Mirror.Pack
import Mirror.Pad
noncomputable section
namespace PolynomialVFT.Mirror
open Finset Module Generate.Field FieldDomain
attribute [local instance] Classical.propDecidable
variable {p r s n d q : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

def result (q s d : ℕ) (a : K) (x : ℕ) := reduce q (b.equivFun (raw b s d a x))

theorem pair (hp : 3 ≤ p) (hq : p^(r+1) < 2*q) {u v : K}
    (he : reduce q (b.equivFun u) = reduce q (b.equivFun v)) : u = v ∨ u = -v := by
  rcases alternatives hp hq he with h|h
  · exact Or.inl (b.equivFun.injective h)
  · exact Or.inr (b.equivFun.injective (by rw [map_neg,h]))

theorem block_inj {x y : ℕ} (hp : 2*s < p) (hs : 0 < s)
    (hx : x < (p^(r+1))^d*spanSize p r s) (hy : y < (p^(r+1))^d*spanSize p r s)
    (hne : x ≠ y) : block b s d x ≠ block b s d y := by
  intro he
  exact hne (pad_inj hp hs (FieldDomain.inject (labels b)
    (pad_lt hp hs hx) (pad_lt hp hs hy) he))

theorem raw_bucket (hp : 2*s < p) (hs : 0 < s) (a z : K) :
    count (fun x : Fin n => raw b s d a x.val = z) ≤ (n-1)/spanSize p r s+1 := by
  let g (x : Fin n) : Fin ((n-1)/spanSize p r s+1) :=
    ⟨x.val/spanSize p r s,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.val ≤ n-1))⟩
  rw [count_def,← Fintype.card_fin ((n-1)/spanSize p r s+1),← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  intro x hx y hy he
  have hm : pad p s x.val / p^(r+1) = pad p s y.val / p^(r+1) := by
    rw [pad_div hp hs,pad_div hp hs]
    exact congrArg Fin.val he
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  apply Fin.ext
  apply pad_inj hp hs
  apply FieldDomain.second (d:=d) (labels b) hm
  simp only [raw,block,fieldHash,code,hm] at ht
  exact add_left_cancel ht

theorem bucket (hp : 2*s < p) (hs : 0 < s) (hq : p^(r+1) < 2*q)
    (a : K) (z : ZMod q) :
    count (fun x : Fin n => result b q s d a x.val = z) ≤ 2*((n-1)/spanSize p r s+1) := by
  by_cases he : ∃ x : Fin n, result b q s d a x.val = z
  · obtain ⟨y,rfl⟩ := he
    let v := raw b s d a y.val
    rw [two_mul]
    refine le_trans (count_mono ?_) ((count_or _ _).trans (Nat.add_le_add
      (raw_bucket (n:=n) (d:=d) b hp hs a v) (raw_bucket (d:=d) b hp hs a (-v))))
    exact fun _ h => pair b (by omega) hq h
  · push Not at he
    simp [count,he]

theorem negative (a : K) (x : (Fin d → K) × K) : fieldHash a (-x) = -fieldHash a x := by
  simp [fieldHash,message,Finset.sum_neg_distrib,add_comm]

theorem collisions [Fintype K] (hp : 2*s < p) (hs : 0 < s) (hq : p^(r+1) < 2*q)
    (hv : n ≤ (p^(r+1))^d*spanSize p r s) (x y : Fin n) (hne : x ≠ y) :
    count (fun a => result b q s d a x.val = result b q s d a y.val) ≤ 2*d := by
  have hi := block_inj b hp hs (x.isLt.trans_le hv) (y.isLt.trans_le hv) (Fin.val_ne_of_ne hne)
  rw [two_mul]
  refine le_trans (count_mono ?_) ((count_or _ _).trans (Nat.add_le_add
    ((theorem52 K d).1 _ _ hi) ((theorem52 K d).1 _ _ (opposite b hp hs d x.val y.val))))
  intro a ha
  rw [negative]
  exact pair b (by omega) hq ha

end PolynomialVFT.Mirror
