import Unlayered.RoundDetours
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Annulus Grid Inner Product
noncomputable section
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

theorem proposition10 {a b : P.Idx} (h : a.2 = b.2) (s : Place P) :
    x b.1.val = x s + δ (x s) (x (target P.hi b)) (x a.1.val) (x (target P.hi a)) ∧
    y b.1.val = y s + δ (y s) (y (target P.hi b)) (y a.1.val) (y (target P.hi a)) := by
  obtain ⟨_,hx,hy⟩ := InnerGrid.translate P.hi P.divides a b h
  exact ⟨Inner.update hx.symm,Inner.update hy.symm⟩

def coordinates (o : Cell n (2*n)) : Accounting.Point := realPoint (x o,y o)

theorem unit_total (a : (R.config hn).Demand) :
    let w := (R.config hn).label a
    let v := realPoint (R.vecO w)
    R.unit w = Accounting.unitLength (((R.config hn).path a).length : ℝ)
      (len (R.config hn).ho a * Accounting.norm v) := by
  dsimp only
  have hp : 0 < (len (R.config hn).ho a : ℝ) := by
    exact_mod_cast (spec (R.config hn).ho a).choose_spec.2.2.1
  rw [((R.config hn).path_spec a).1,Config.reference,Nat.cast_mul,
    Nat.cast_add,Nat.cast_add,Nat.cast_one,R.z hn,span,Accounting.unitLength,
    mul_div_mul_left _ _ hp.ne']
  rfl

theorem projection_delta (a : (R.config hn).Demand) (o o' : (R.config hn).O) :
    let w := (R.config hn).label a
    (R.separation hn a).D o' - (R.separation hn a).D o =
      R.unit w * Accounting.projection (realPoint (R.vecO w)) (coordinates o' - coordinates o) := by
  dsimp only
  let w := (R.config hn).label a
  have he : (R.normal a.2).form a.2.val = Outer.sq (R.vecO w) := by
    simp only [Functional.form,normal,Outer.sq,pow_two]
    rw [R.match_vec a.2];rfl
  have he' : ((R.normal a.2).form a.2.val : ℝ) = length (R.vecO w)^2 := by rw [he,square]
  rw [Config.Separation.D,Config.Separation.D,← mul_sub,sub_sub_sub_cancel_right,
    Functional.difference,R.price hn]
  unfold unit Accounting.unitLength Accounting.projection
  erw [span]
  change B w * (R.normal a.2).score (x o'-x o,y o'-y o) =
    B w / length (R.vecO w) * (_ / length (R.vecO w))
  rw [Functional.score,he']
  simp only [Functional.form,normal,coordinates,realPoint,Prod.fst_sub,Prod.snd_sub]
  rw [show a.2.val = R.vecO w from R.match_vec a.2]
  push_cast; unfold w; ring!

end
end Unlayered.Round.Setup
