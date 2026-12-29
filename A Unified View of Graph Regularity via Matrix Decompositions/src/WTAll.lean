import WTSolve
open Finset
namespace GraphRegularity.WT
open TableRun Machine Cost Algorithmic
variable {V : Type} [Fintype V] [DecidableEq V] {n a c q : ℕ}
variable (e : Fin n ≃ V)

def allRows : List V → Timed (List (Row n))
  | [] => ([blank n],20*n+32)
  | v::vs =>
    let x := singleton n (e.symm v)
    let t := allRows vs
    (t.1.flatMap (fun y => [y,unite x y]),t.2+(20*n+32)*(1+t.1.length))

omit [Fintype V] in
theorem all_eq (xs : List V) :
    (allRows e xs).1 = (allSides xs).map (encode e) := by
  induction xs with
  | nil => simp [allRows,allSides,blank_eq e]
  | cons v vs ih =>
    rw [allRows]
    dsimp only
    rw [ih]
    unfold allSides
    rw [List.sublists_cons,List.bind_eq_flatMap]
    simp only [List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil,
      singleton_eq,unite_eq,List.toFinset_cons,singleton_union]

omit [Fintype V] [DecidableEq V] in
theorem all_time (xs : List V) : (allRows e xs).2 ≤ (20*n+32)*(2*2^xs.length) := by
  induction xs with
  | nil => simp [allRows]
  | cons v vs ih =>
    rw [allRows,List.length_cons,pow_succ]
    dsimp only
    have sz : (allRows e vs).1.length = 2^vs.length := by
      classical
      rw [all_eq,List.length_map,all_length]
    rw [sz]
    apply (Nat.add_le_add_right ih _).trans
    rw [← mul_add]
    have h : 0 < 2^vs.length := by positivity
    exact Nat.mul_le_mul_left _ (by omega)

variable (E : Fin (Fintype.card V) ≃ V)
variable (B : V × V → ℚ) (ok : ℕ → Bool) (b : Bool)
def exhaustive (xs : List V) (a : ℕ) :=
  let L := allRows e xs
  let t := walk e B b (width n a) ok L.1
  (t.1,L.2+t.2)

theorem exhaustive_ok (v : V) (xs : List V) (sz : xs.length = Fintype.card V)
    (hb : ∀ p, Bits a (B p:ℝ)) (hc : Fintype.card V ≤ c*q^2) :
    let t := exhaustive E B ok b xs a
    t.1 = encode E (scan B ok b (allSides xs)).1 ∧ t.2 ≤ limit (Fintype.card V) a c q := by
  let N := Fintype.card V
  let m := DPTime.ceiling N c q
  have p : 2^xs.length ≤ m := by
    rw [sz]
    have g : c*q^2 ≤ 4*Fast.exponent c q := by
      unfold Fast.exponent
      rw [Nat.mul_add _ (1 + _) _,Nat.mul_add _ 1 _,Nat.mul_one]
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hc.trans g)).trans (Nat.le_add_right _ _)
  have h : (allSides xs).length ≤ m := by rwa [all_length]
  have u := all_time E xs
  have a' : a ≤ width N a := Nat.le_add_right _ _
  obtain ⟨val,tm⟩ := walk_ok E B b (fun x => (hb x).mono a') ok (allSides xs)
  unfold exhaustive
  dsimp only
  rw [all_eq]
  refine ⟨val,sep v ?_⟩
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  rw [mul_assoc (2*Fintype.card V),mul_comm (DPTime.charge _),perSlot,add_mul]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  apply Nat.add_le_add _ (tm.trans (scan_room h))
  exact u.trans (Nat.mul_le_mul (Nat.le_add_left _ _)
    (by change 2*2^xs.length ≤ DPTime.charge m; unfold DPTime.charge; nlinarith))

end GraphRegularity.WT
