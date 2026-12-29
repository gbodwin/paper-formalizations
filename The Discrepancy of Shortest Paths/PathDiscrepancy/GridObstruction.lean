import PathDiscrepancy.SquareColor

/-! Full square-grid counterexample at unbounded sizes. The same n
counts distinct affine lines and points. Every incidence is retained. -/
namespace PathDiscrepancy.Square
open Finset PointLine

structure Example (t : ℕ) (P : Finset Tag) : Prop where
  pos : 0 < t
  count : P.card = (side t)^2
  equal : (sites (side t)).card = P.card
  points_injective : Function.Injective see
  lines_injective : Set.InjOn (straight (side t)) P
  incidence : ∀ i ∈ P, ∀ x ∈ sites (side t),
    x ∈ row (side t) i ↔ onLine (see x) (straight (side t) i)
  lengths : ∀ i ∈ P, 32*t^2 ≤ (row (side t) i).card ∧ (row (side t) i).card ≤ 4096*t^2
  degrees : ∀ x ∈ sites (side t), 3*t^2 ≤ (pencil (side t) P x).card ∧
    (pencil (side t) P x).card ≤ 8448*t^2

theorem construct {t : ℕ} {P : Finset Tag} (p : 0 < t) (lo : first t ⊆ P)
    (hi : P ⊆ first t ∪ second t) (cnt : P.card = (side t)^2) : Example t P := by
  have good (l : Tag) (h : l ∈ P) := lengths p (hi h)
  exact ⟨p,cnt,(size_sites _).trans cnt.symm,see_inj,
    fun _ m _ n e => straight_inj (good _ m).1 (good _ n).1 e,
    fun _ m _ h => incident (good _ m).1 h,fun _ m => (good _ m).2,loads p lo hi⟩

theorem obstruction (n B : ℕ) :
    ∃ (t : ℕ) (P : Finset Tag), n ≤ P.card ∧ Example t P ∧
      ∃ c, B*(RMS.squares P (row (side t)) (sites (side t)) c)^3 < P.card^4 := by
  obtain ⟨q,m,g,h,pr,lo,up⟩ := scales (n+B*((32+1)^2+1)^3+1)
  have b : 0 < q := by omega
  obtain ⟨P,x,y,cnt⟩ := select (Nat.pow_pos b (n := 2))
  have cap : B*((32+1)^2+1)^3 < (4*q)^3 :=
    (show B*((32+1)^2+1)^3 < 4*q by omega).trans_le (Nat.le_self_pow (by decide) _)
  have size : n ≤ P.card := by
    rw [cnt,side]
    have k : n ≤ q^2 := (show n ≤ q by omega).trans (Nat.le_self_pow (by decide) _)
    exact (show n ≤ 16*q^2 by omega).trans
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_self_pow (by decide) _))
  exact ⟨q^2,P,size,construct (Nat.pow_pos b) x y cnt,color (by omega) pr lo up y cnt cap⟩

end PathDiscrepancy.Square
