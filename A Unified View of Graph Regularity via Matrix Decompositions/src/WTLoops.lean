import WTPad
open Finset
namespace GraphRegularity.WT
open Machine Cost TableRun
variable {V : Type} [Fintype V] [DecidableEq V] {n a c q d : ℕ}

def loopWords (e : Fin n ≃ V) (v : V) (xs : List V) (B : V × V → ℚ) (ok : ℕ → Bool)
    (b : Bool) (a : ℕ) (Z : Option (Data V)) : Timed (Row n) :=
  let f := route e B
  let t := if f.1 then executeWords e v xs B ok b a Z else padWords e xs B a ok b
  (t.1,f.2+t.2)

def loopBound (n a c q d : ℕ) := guardPrice n+(total n a c q+padBound n a d)

theorem loop_executed (E : Fin (Fintype.card V) ≃ V) (v : V) (xs : List V)
    (hn : xs.Nodup) (hu : xs.toFinset = univ)
    (B : V × V → ℚ) (hb : ∀ p, Bits a (B p:ℝ))
    (ok : ℕ → Bool) (b : Bool) {Z : Option (Data V)}
    {A : Mat V} (ha : ∀ p, (B p:ℝ) = A p) (bin : Loops.Binary A)
    (h : Loops.useDP A → Ready (Fintype.card V) a c q Z)
    (hc : ¬Loops.useDP A → (Loops.pool A).card ≤ d*(Fintype.card V+1)) :
    let u := loopWords E v xs B ok b a Z
    u.1 = encode E (loops v xs B Z ok b).1 ∧
    u.2 ≤ loopBound (Fintype.card V) a c q d := by
  unfold loopWords loops
  dsimp only
  by_cases yes : Loops.useDP A
  · rw [ite_eq_left ((route_ok E ha bin).mpr yes),ite_eq_left ((guard_ok ha).mpr yes)]
    obtain ⟨eq,tm⟩ := executed E v xs hn hu B hb ok b (h yes)
    exact ⟨eq,Nat.add_le_add_left (tm.trans (Nat.le_add_right _ _)) _⟩
  rw [ite_eq_right (mt (route_ok E ha bin).mp yes),ite_eq_right (mt (guard_ok ha).mp yes)]
  obtain ⟨eq,tm⟩ := pad_ok xs ha bin E hn hu hb ok b (hc yes)
  exact ⟨eq,Nat.add_le_add_left (tm.trans (Nat.le_add_left _ _)) _⟩

end GraphRegularity.WT
