import RRun
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost
variable {n b : ℕ} {A : MatrixQ n} {η : ℚ}

def payload (Y : Occ.Result (Fin n)) := (Y.partition,Y.node,Y.edge)

def genCost (n b U : ℕ) :=
  WL.price (b+n) 1 + n*repeatStep n (b+n) U + graphTime n (b+n) + 6

def divideWord (n : ℕ) (ht : Bits b (η:ℝ)) :
    Bill (η / (n:ℚ)) (WL.price (b+n) 1) :=
  runE (.binary .div (.lit η) (.lit n)) ⟨⟨ht.mono (Nat.le_add_right b n),
    natBit (Nat.le_add_left n b)⟩,le_rfl⟩

theorem divideBits (n : ℕ) (ht : Bits b (η:ℝ)) :
    Bits (b+n) ((divideWord n ht).out:ℝ) := by
  rw [(divideWord n ht).exactOut,Rat.cast_div,Rat.cast_natCast]
  exact ht.div (Bits.nat le_rfl)

variable [NeZero n]
def generateWord (q : OracleQ n) (U : ℕ) (mode : Bool)
    (ha : Sized b A) (ht : Bits b (η:ℝ)) (k : ℕ) :
    Bill (payload (Occ.generate (Equiv.refl _) q U A mode η k)) (genCost n b U) := by
  exact if ok : 0 < k ∧ 0 < η.num then by
    have ho : 0 < k ∧ 0 < η := ⟨ok.1,Rat.num_pos.mp ok.2⟩
    exact if small : k < n then by
      let t := divideWord n ht
      have hp := divideBits n ht
      have h := ha.mono (Nat.le_add_right b n)
      let l := repeatWord q U mode h hp k
      let g := graphWord l.out.best h hp
      refine ⟨(l.out.best,g.out.1,g.out.2),t.ticks+l.ticks+g.ticks+6,?_,
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t.within
          (l.within.trans (Nat.mul_le_mul_right _ small.le))) g.within) _⟩
      rw [g.exactOut,l.exactOut,(divideWord n ht).exactOut,Occ.generate,
        ite_eq_left ho,Fintype.card_fin,ite_eq_left small]
      unfold setup
      rw [Fintype.card_fin]
      rfl
    else by
      exact ⟨payload (identityGraph (Equiv.refl _) A),6,by
        rw [Occ.generate,ite_eq_left ho,Fintype.card_fin,ite_eq_right small]; rfl,
        Nat.le_add_left _ _⟩
  else by
    have hn : ¬(0 < k ∧ 0 < η) := by rwa [← Rat.num_pos]
    exact ⟨payload (empty _),6,by rw [Occ.generate,ite_eq_right hn]; rfl,Nat.le_add_left _ _⟩

end GraphRegularity.Occ.Word
