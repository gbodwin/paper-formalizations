import OccLiteral
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform GraphRegularity.Cost
variable {V : Type} {n b w : ℕ} [Fintype V] [Nonempty V]
variable {c : Config V n} {G : Graph V} {Q : Mat V → Cut V}

def padWidth (m b w : ℕ) := 4+w+w+(w+(m*m*(b+1)+m*(b+1)+1+2))+m

omit [Nonempty V] in
theorem padding_bits {A : Table V} {a C ε : ℚ} (e : V ≃ Fin n)
    (q : Table V → Cut V) (U : ℕ) (mode : Bool)
    (hg : RefineRun.lift A = G.adj) (hb : ∀ p, Bits b (G.adj p))
    (ha : Bits w (a:ℝ)) (hC : Bits w (C:ℝ)) (he : Bits w (ε:ℝ)) :
    Bits (padWidth (Fintype.card V) b w)
      ((setup e q U A mode (RefineRun.tolerance A a C ε).1).α:ℝ) := by
  simp only [setup,padding_eq,tolerance_eq hg,pad,Calibration.tolerance,Calibration.W,
    Calibrated.weight,total]
  have h := Bits.sum hb
  rw [Fintype.card_prod] at h
  have hw := (h.add (Bits.sum fun i => hb (i,i))).div
    (show Bits 2 (2:ℝ) by exact_mod_cast Bits.nat (Nat.le_refl 2))
  have four : Bits 4 (4:ℝ) := by exact_mod_cast Bits.nat (Nat.le_refl 4)
  exact ((((four.mul ha).mul he).mul (hC.mul hw))).div (Bits.nat (Nat.le_refl _))

theorem live_bits (ok : Correct c G Q) (hb : ∀ p, Bits b (G.adj p)) (hw : Bits w (c.α:ℝ))
    (i : ℕ) :
    let m := Fintype.card V
    let p := (Occ.run c i).current
    let R := (RefineRun.residual c.e c.A c.α p.f).1
    let d := Block.matrix m b w
    let f := DPTime.scoreBits m d
    (∀ j, Bits d (RefineRun.lift R j)) ∧
      (∀ k j, Bits d (RefineRun.lift (localQuery c.e R p.f k).1 j)) ∧
      Bits (if c.strong then m*m*(f+1) else f) ((tick c p).score:ℝ) := by
  intro m p R d f
  let : DecidableEq p.state.J := inferInstanceAs (DecidableEq (Fin p.k))
  have h := RefineRun.readings ok.adj ok.pos c.e p.state hb hw
  refine ⟨h.1,h.2,?_⟩
  rw [(take_step ok p (live ok i)).2.1]
  have z := Block.score hb hw (Rat.cast_pos.mpr ok.pos) Q i
  by_cases hs : c.strong = true
  · simp only [price,track,ite_eq_left hs]; exact z.1
  · simp only [price,track,ite_eq_right hs]; exact z.2

theorem output_bits (ok : Correct c G Q) (hb : ∀ p, Bits b (G.adj p)) (hw : Bits w (c.α:ℝ))
    (l : Log V) :
    let m := Fintype.card V
    let d := Block.node m b w
    (∀ i, Bits d ((finish c l).node i:ℝ)) ∧
      (∀ p, Bits (m*m*(b+1)+m*m*(d+d+1)) (RefineRun.lift (finish c l).edge p)) := by
  intro m d
  have a := (Block.readings hb hw (Rat.cast_pos.mpr ok.pos) l.best.state).1
  have enc := encoded ok l
  constructor
  · intro i
    rw [enc.1]; exact a i
  · intro p
    rw [enc.2.1]
    change Bits _ (density G.adj (observed G.adj c.α) l.best.f (block l.best.f p))
    unfold density weight
    simp only [root_sq (positive ok)]
    have x := DPTime.subset_sum hb (cell l.best.f (block l.best.f p))
    have y := DPTime.subset_sum (fun p : V × V => (a p.1).mul (a p.2))
      (cell l.best.f (block l.best.f p))
    rw [Fintype.card_prod] at x y
    exact x.div y
end GraphRegularity.Occ
