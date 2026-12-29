import OccGraph
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]
variable {c : Config V n} {G : Graph V} {Q : Mat V → Cut V} {K B η : ℝ} {k : ℕ}

def Weak (G : Graph V) (Y : Result V) (E : ℝ) :=
  ∃ H, Encodes Y H ∧ ∀ C, |rect (G.adj - H.adj) C| ≤ E

def Strong (G : Graph V) (Y : Result V) (E : ℝ) :=
  ∃ H, Encodes Y H ∧ ∀ D, Within Y.partition.f D → tests (G.adj - H.adj) D ≤ E

theorem weak_run (ok : Correct c G Q) (mode : c.strong = false)
    (padok : (Fintype.card V:ℝ) * c.α ≤ η) (hk : 0 < k)
    (pr : ∃ d, Pseudo G.adj d k B) (cal : B ≤ Real.sqrt k * η)
    (hK : 0 ≤ K) (oracle : Oracle.Guarantee Q K) :
    (finish c (Occ.run c k)).partition.k ≤ 4^k ∧
    Weak G (finish c (Occ.run c k)) (K*(17*η)) := by
  let l := Occ.run c k
  obtain ⟨j,hj,h⟩ := (selected ok hk).1
  have bound := size_eq l.best h
  have near := optimal ok (weakState_bounds G c.α Q hk).1
  simp only [price,track,mode,Bool.false_eq_true,ite_false] at bound near
  have s := weak_found G c.α Q (Rat.cast_pos.mpr ok.pos) padok hk pr cal
  have g : singleAmount G c.α Q l.best.state ≤ 17 * η := near.trans s
  refine ⟨bound.trans_le ((parts G _ Q j).trans (Nat.pow_le_pow_right (by decide) hj.le)),
    _,encoded ok l,fun D => ?_⟩
  exact (oracle (err G c.α l.best.state) D).trans (mul_le_mul_of_nonneg_left g hK)

theorem strong_run (ok : Correct c G Q) (mode : c.strong = true) (he : 0 < η)
    (padok : (Fintype.card V:ℝ) * c.α ≤ η) (hk : 0 < k)
    (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B) (cal : B ≤ Real.sqrt k * η)
    (hK : 0 ≤ K) (oracle : Oracle.Guarantee Q K) :
    (finish c (Occ.run c k)).partition.k ≤ tw (5*k) ∧
    Strong G (finish c (Occ.run c k)) (K*(11*η)) := by
  let l := Occ.run c k
  obtain ⟨j,hj,h⟩ := (selected ok hk).1
  have bound := size_eq l.best h
  have near := optimal ok (chosen_bounds G c.α Q hk).1
  simp only [price,track,mode,ite_true] at bound near
  have s := reached G c.α Q he (Rat.cast_pos.mpr ok.pos) padok hk pr cal
  have g : amount G c.α Q l.best.state ≤ 11 * η := near.trans s
  refine ⟨bound.trans_le ((width G _ Q j).trans
    (tw_mono.monotone (Nat.mul_le_mul_left _ hj.le))),_,encoded ok l,fun D hd => ?_⟩
  exact (compete (err G c.α l.best.state) hd oracle).trans
    (mul_le_mul_of_nonneg_left g hK)
end GraphRegularity.Occ
