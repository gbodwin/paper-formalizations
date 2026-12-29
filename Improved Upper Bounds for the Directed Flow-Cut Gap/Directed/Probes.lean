import Directed.PathCost
namespace Directed.Cost
open Program Witness Finset

variable {V J : Type} [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J]
    (U : Finset V) (w d : J → V → ℚ) (M : ℚ)

def seek {X : Type} (p : X → Bool) : List X → Option X × ℕ
  | [] => (none,0)
  | x::l =>
    if p x then (some x,1)
    else
      let r := seek p l
      (r.1,r.2+1)

theorem seek_spec {X : Type} (p : X → Bool) (l : List X) :
    (seek p l).1 = l.find? p ∧ (seek p l).2 ≤ l.length := by
  induction l with
  | nil => simp [seek]
  | cons x l ih =>
    cases h : p x <;> simp [seek,List.find?,h,ih]

omit [LinearOrder V] in
theorem menu_le : (menu w d).length ≤ Fintype.card J * (2*Fintype.card V+1) := by
  have hh (j : J) : (levels (w j) (d j)).card ≤ 2*Fintype.card V+1 := by
    unfold levels
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ)
  let f := fun j => ((levels (w j) (d j)).sort (· ≤ ·)).map (fun t => (j,t))
  suffices ∀ l : List J, (l.flatMap f).length ≤ l.length*(2*Fintype.card V+1) by
    simpa [menu,f] using this (univ.sort (· ≤ ·))
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm _ (2*_+1)]
    exact Nat.add_le_add (by simpa [f] using hh x) ih

def limit (V J : Type) [Fintype V] [Fintype J] := Fintype.card J * (2*Fintype.card V+1)

def roundCost (coin : ℕ → Bool) (q : ℕ) :
    ℕ → Finset (V × V) → (Finset V × Finset (V × V)) × ℕ
  | 0,H => ((∅,H),0)
  | n+1,H =>
    if 2*H.card ≤ q then ((∅,H),0) else
      let L := menu w d
      let r := seek (accept U w d M H) (if coin n then L.reverse else L)
      match r.1 with
      | none => ((∅,H),r.2)
      | some (j,t) =>
        let z := roundCost coin q n (H \ covers H (d j) t)
        ((hit U (w j) (d j) t ∪ z.1.1,z.1.2),r.2+z.2)

theorem round_spec (coin : ℕ → Bool) (q n : ℕ) (H : Finset (V × V)) :
    let z := roundCost U w d M coin q n H
    z.1 = block U w d M coin q n H ∧ z.2 ≤ n*limit V J := by
  induction n generalizing H with
  | zero => simp [roundCost,block]
  | succ n ih =>
    rw [roundCost,block]
    by_cases e : 2*H.card ≤ q
    · simp [e]
    let L := if coin n then (menu w d).reverse else menu w d
    let r := seek (accept U w d M H) L
    have h1 : r.1 = chooseLevel w d U M H (coin n) := (seek_spec _ _).1
    have h2 : r.2 ≤ limit V J := (seek_spec _ _).2.trans (by
      unfold L; split <;> simpa [limit] using menu_le w d)
    simp only [e,↓reduceIte,← h1,Nat.succ_mul n (limit V J)]
    generalize r.1 = y
    cases y with
    | none => exact ⟨rfl, h2.trans (Nat.le_add_left _ _)⟩
    | some z =>
      obtain ⟨j,t⟩ := z
      obtain ⟨ha,hb⟩ := ih (H \ covers H (d j) t)
      exact ⟨by simp only [ha], (Nat.add_le_add h2 hb).trans_eq (Nat.add_comm ..)⟩

def sweepCost (coin : ℕ → ℕ → Bool) :
    ℕ → Finset (V × V) → Finset V × ℕ
  | 0,_ => (∅,0)
  | l+1,H =>
    if H = ∅ then (∅,0) else
      let z := roundCost U w d M (coin l) H.card H.card H
      let y := sweepCost coin l z.1.2
      (z.1.1 ∪ y.1,z.2+y.2)

theorem sweep_spec (coin : ℕ → ℕ → Bool) (l : ℕ) (H : Finset (V × V)) :
    let z := sweepCost U w d M coin l H
    z.1 = sweep U w d M coin l H ∧ z.2 ≤ l*(Fintype.card V^2 * limit V J) := by
  induction l generalizing H with
  | zero => simp [sweepCost,sweep]
  | succ l ih =>
    rw [sweepCost,sweep]
    by_cases e : H = ∅
    · simp [e]
    obtain ⟨ha,hb⟩ := round_spec U w d M (coin l) H.card H.card H
    have ht : H.card ≤ Fintype.card V^2 := by simpa [Fintype.card_prod,sq] using card_le_univ H
    simp only [e,↓reduceIte,ha,Nat.succ_mul]
    obtain ⟨hc,hd⟩ := ih (block U w d M (coin l) H.card H.card H).2
    exact ⟨by rw [hc],(Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ ht)) hd).trans_eq
      (Nat.add_comm ..)⟩
end Directed.Cost
