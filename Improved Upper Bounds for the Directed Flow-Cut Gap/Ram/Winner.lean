import Ram.Loop
namespace Directed.Ram
open Finset Maker
variable {V : Type} [Fintype V] [LinearOrder V]

def difference (u : Finset V) :=
  skim (fun i => (decide (i ∉ u),3+4*u.card)) (ids V)
def diffFee (n : ℕ) := 1+n*(3+4*n+6)
theorem diff_spec (u : Finset V) :
    (difference u).1.toFinset = univ \ u ∧ (difference u).1.length = Maker.cost u ∧
    (difference u).2 ≤ diffFee (Fintype.card V) := by
  have e : (difference u).1.toFinset = univ \ u := by ext; simp [difference,skim_eq]
  have h : (difference u).1.Nodup := by
    rw [difference,skim_eq]
    exact (Finset.sort_nodup ..).filter _
  refine ⟨e,by rw [← List.toFinset_card_of_nodup h,e]; rfl,?_⟩
  unfold difference
  apply le_trans (skim_fee (p:=3+4*u.card) (fun _ _ => le_rfl))
  rw [ids_size]
  have q := card_le_univ u
  unfold diffFee
  gcongr

def updateBest (a : Option (Finset V)) (b : Finset V) : Paid (Option (Finset V)) :=
  match a with
  | none => (some b,4)
  | some c =>
    let x := difference b
    let y := difference c
    (if x.1.length < y.1.length then some b else some c,x.2+y.2+8)

def win : List (Finset V) → Option (Finset V) → Paid (Option (Finset V))
 | [],a => (a,2)
 | b::t,a =>
    let z := updateBest a b
    let w := win t z.1
    (w.1,z.2+w.2+4)
def winStep (n : ℕ) := diffFee n+diffFee n+12

theorem win_spec (l : List (Finset V)) (a : Option (Finset V)) :
    (win l a).1 = l.foldl (List.argAux (fun b c => Maker.cost b < Maker.cost c)) a ∧
    (win l a).2 ≤ 2+l.length*winStep (Fintype.card V) := by
  induction l generalizing a with
  | nil => simp [win]
  | cons b l ih =>
    have r := (ih (updateBest a b).1).2
    have t : (updateBest a b).2+4 ≤ winStep (Fintype.card V) := by
      cases a with
      | none => simp only [updateBest,winStep]; omega
      | some c =>
        have x := (diff_spec b).2.2
        have y := (diff_spec c).2.2
        simp only [updateBest,winStep]; omega
    simp only [win,(ih _).1,List.foldl_cons,List.length_cons,Nat.succ_mul l.length]
    constructor
    · cases a with
      | none => rfl
      | some c => simp only [updateBest,List.argAux,(diff_spec b).2.1,(diff_spec c).2.1]
    omega

def choose (l : List (Finset V)) :=
  let t := win l none
  let f := difference (t.1.getD ∅)
  (f.1.toFinset,t.2+f.2+6)
def finalFee (n k : ℕ) := 2+k*winStep n+diffFee n+6
theorem choose_spec (l : List (Finset V)) :
    (choose l).1 = answer l ∧ (choose l).2 ≤ finalFee (Fintype.card V) l.length := by
  have h := win_spec l none
  simp only [choose,h.1,(diff_spec _).1]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add h.2 (diff_spec _).2.2) _⟩
end Directed.Ram
