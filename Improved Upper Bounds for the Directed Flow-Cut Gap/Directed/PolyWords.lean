import Directed.PolyGrid
namespace Directed.Poly
open Finset Height
variable {I J : Type} [Fintype I] [Fintype J] {n e : ℕ}

abbrev Word (k : ℕ) := Fin (2^k)
abbrev Fraction (e : ℕ) := Word (e+2) × Word (e+2)
abbrev Record (n e : ℕ) := Word (n+1) × Fraction e
abbrev Packet (J : Type) (n e : ℕ) := (J → Fraction e) × (Fin n → Record n e)

def readQ (p : Fraction e) : ℚ := (p.1.val:ℚ) / p.2.val
def readY (labels : I ↪ Word (n+1)) (p : Fin n → Record n e) (i : I) :=
  ∑ k, if (p k).1 = labels i then readQ (p k).2 else 0

def packetBits (n e : ℕ) := ((e+2)+(e+2))*n + ((n+1)+((e+2)+(e+2)))*n

theorem packet_card (J : Type) [Fintype J] [DecidableEq J] (e : ℕ) :
    Fintype.card (Packet J (Fintype.card J) e) = 2^packetBits (Fintype.card J) e := by
  classical
  simp only [Packet,Record,Fraction,Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,packetBits,pow_add,pow_mul]

theorem encodable {q : ℚ} (h : Small (e+1) q) (a : 0 ≤ q) :
    ∃ p : Fraction e, readQ p = q := by
  have le : (2:ℕ)^(e+1) < 2^(e+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨(⟨q.num.natAbs,h.1.trans_lt le⟩,⟨q.den,h.2.trans_lt le⟩),?_⟩
  unfold readQ
  dsimp only
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a),Rat.num_div_den]

def padding (n e : ℕ) : Record n e :=
  (⟨0,by positivity⟩,⟨0,by positivity⟩,⟨1,by
    exact Nat.one_lt_two_pow (by omega)⟩)

omit [Fintype I] in
theorem pad_zero (l : I ↪ Word (n+1)) (i : I) :
    (if (padding n e).1 = l i then readQ (padding n e).2 else 0) = 0 := by
  simp [padding,readQ]

theorem encode_dual (l : I ↪ Word (n+1)) {y : I → ℚ}
    (sz : (supp y).card ≤ n) (h : ∀ i, Small (e+1) (y i)) (nn : ∀ i, 0 ≤ y i) :
    ∃ p : Fin n → Record n e, readY l p = y := by
  classical
  choose f hf using fun i => encodable (h i) (nn i)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α:=↥(supp y)) (β:=Fin n) (by rw [Fintype.card_coe,Fintype.card_fin]; exact sz)
  let p := Function.extend g (fun i => (l i.val,f i.val)) (fun _ => padding n e)
  have at_g (i : ↥(supp y)) : p (g i) = (l i.val,f i.val) :=
    g.injective.extend_apply _ _ _
  have skip (i : I) (k : Fin n) (ne : ∀ j : ↥(supp y), g j = k → j.val ≠ i) :
      (if (p k).1 = l i then readQ (p k).2 else 0) = 0 := by
    by_cases a : ∃ j, g j = k
    · obtain ⟨j,rfl⟩ := a
      rw [at_g]
      exact ite_eq_right (fun eq => ne j rfl (l.injective eq))
    rw [show p k = padding n e from Function.extend_apply' _ _ _ a]
    exact pad_zero l i
  refine ⟨p,?_⟩
  funext i
  unfold readY
  by_cases m : i ∈ supp y
  · let j : ↥(supp y) := ⟨i,m⟩
    rw [sum_eq_single (g j)]
    · rw [at_g]
      simpa only [j,↓reduceIte] using hf i
    · intro k _ ne
      apply skip
      intro j' eq u
      exact ne (eq.symm.trans (congrArg g (Subtype.ext u)))
    simp
  have eq : y i = 0 := by simpa [supp] using m
  rw [eq]
  exact sum_eq_zero fun k _ => skip i k fun j _ he => m (he ▸ j.property)
end Directed.Poly
