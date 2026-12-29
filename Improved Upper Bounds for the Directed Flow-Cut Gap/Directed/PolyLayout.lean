import Directed.PolyHistory
namespace Directed.Poly
variable {J : Type} {n e k : ℕ}

abbrev PairIndex (e : ℕ) := Fin (e+2) ⊕ Fin (e+2)
abbrev Position (J : Type) (n e : ℕ) :=
  (J × PairIndex e) ⊕ (Fin n × (Fin (n+1) ⊕ PairIndex e))

def binary (w : Word k) (i : Fin k) := w.val.testBit i.val
def pairBits (p : Fraction e) : PairIndex e → Bool :=
  Sum.elim (binary p.1) (binary p.2)
def write (p : Packet J n e) : Position J n e → Bool :=
  Sum.elim (fun a => pairBits (p.1 a.1) a.2)
    (fun a => Sum.elim (binary (p.2 a.1).1) (pairBits (p.2 a.1).2) a.2)

theorem binary_inj : Function.Injective (binary (k:=k)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : i < k
  · exact congrFun h ⟨i,p⟩
  have t := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (le_of_not_gt p)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le t),Nat.testBit_lt_two_pow (y.isLt.trans_le t)]

theorem pair_inj : Function.Injective (pairBits (e:=e)) := by
  intro x y h
  exact Prod.ext (binary_inj (funext fun i => congrFun h (.inl i)))
    (binary_inj (funext fun i => congrFun h (.inr i)))

theorem write_inj : Function.Injective (write (J:=J) (n:=n) (e:=e)) := by
  intro x y h
  apply Prod.ext
  · funext j
    exact pair_inj (funext fun i => congrFun h (.inl (j,i)))
  funext j
  exact Prod.ext (binary_inj (funext fun i => congrFun h (.inr (j,.inl i))))
    (pair_inj (funext fun i => congrFun h (.inr (j,.inr i))))

theorem positions (J : Type) [Fintype J] (e : ℕ) :
    Fintype.card (Position J (Fintype.card J) e) = packetBits (Fintype.card J) e := by
  simp only [Position,PairIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,packetBits]
  ring

theorem polynomial (n : ℕ) (L : ℚ) :
    size n L = n*(4*((Height.bits L+2*(n^2+1)+n+1)*(n+1))+n+9) := by
  unfold size packetBits power radius Height.coeffBits
  ring
end Directed.Poly
