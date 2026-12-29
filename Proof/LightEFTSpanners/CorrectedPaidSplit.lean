import LightEFTSpanners.CorrectedPaidPaint

/-! A split is accepted only after checking every required pair.
Both capacity tests on a pair are paid. The candidate search stops
at the first valid triple. -/
namespace LightEFTSpanners.Pack.Meter
open Finset
variable {n k m : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {es : List E}

def pairFee (n m k : ℕ) := 4 + 2*querySlots n m (2*k)
def allFee (n m k : ℕ) := scanSlots n (scanSlots n (pairFee n m k))
def tripleFee (n m k : ℕ) := tableSlots n m k + allFee n m k
def splitFee (n m k : ℕ) := tablePass n m k + scanSlots (n*(m*m)) (tripleFee n m k)

def pair (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) (i j : E)
    (a b : Fin n) :=
  let x := ask G D (2*k) a b
  let y := ask (splice G z i j) (D.erase j) (2*k) a b
  (!x.1 || y.1,4+x.2+y.2)

def allPairs (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) (i j : E) :=
  every (fun a => every (pair G D k z i j a) (List.finRange n)) (List.finRange n)

def tryOne (G : Net (Fin n) E) (D : Finset E) (k m : ℕ) (t : Triple n E) :=
  let L := incident G D t.1
  if t.2.1 ∈ L ∧ t.2.2 ∈ L ∧ t.2.1 ≠ t.2.2 then
    let x := allPairs G D k t.1 t.2.1 t.2.2
    (x.1,tableSlots n m k + x.2)
  else (false,tableSlots n m k)

def firstSplit (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) :
    Reduction n E k × ℕ :=
  let r := seek (tryOne G D k es.length) (splits n es)
  let fee := tablePass n es.length k + r.2
  match r.1 with
  | none => (⟨G,D,id⟩,fee)
  | some (z,i,j) => (⟨splice G z i j,D.erase j,restore i j⟩,fee)

theorem allPairs_spec (G : Net (Fin n) E) (hm : D.card ≤ m) (k : ℕ) (z : Fin n) (i j : E) :
    (allPairs G D k z i j).1 = safeTest G D k z i j ∧
      (allPairs G D k z i j).2 ≤ allFee n m k := by
  unfold allFee scanSlots allPairs safeTest
  have hh (a b : Fin n) :
      (pair G D k z i j a b).1 =
        (!(joined G D (2*k) a b) || joined (splice G z i j) (D.erase j) (2*k) a b) ∧
      (pair G D k z i j a b).2 ≤ pairFee n m k := by
    refine ⟨by simp only [pair,(ask_spec _ _ _ _ _).1],?_⟩
    have hx := ask_bound G hm (2*k) a b
    have hy := ask_bound (splice G z i j)
      ((card_le_card (erase_subset j D)).trans hm) (2*k) a b
    dsimp only [pair,pairFee]
    omega
  have h := every_spec (List.finRange n) (fun a _ =>
    every_spec (List.finRange n) (fun b _ => hh a b))
  simpa only [List.length_finRange] using h

theorem tryOne_spec (G : Net (Fin n) E) (hm : D.card ≤ m) (k : ℕ) (t : Triple n E) :
    (tryOne G D k m t).1 = works G D k t ∧
      (tryOne G D k m t).2 ≤ tripleFee n m k := by
  unfold tryOne works tripleFee
  dsimp only
  split
  · rename_i h
    obtain ⟨he,hb⟩ := allPairs_spec G hm k t.1 t.2.1 t.2.2
    simp only [decide_eq_true h,Bool.true_and,he]
    exact ⟨trivial,Nat.add_le_add_left hb _⟩
  · rename_i h
    simp [h]

theorem firstSplit_spec (G : Net (Fin n) E) (hm : D.card ≤ es.length) (k : ℕ) :
    (firstSplit G D es k).1 = doSplit G D es k ∧
      (firstSplit G D es k).2 ≤ splitFee n es.length k := by
  obtain ⟨he,hb⟩ := seek_spec (splits n es) (fun t _ => tryOne_spec G hm k t)
  rw [splits_length] at hb
  unfold firstSplit doSplit splitFee
  dsimp only
  rw [he]
  cases ht : (splits n es).find? (works G D k) with
  | none => exact ⟨rfl,Nat.add_le_add_left hb _⟩
  | some t =>
    obtain ⟨z,i,j⟩ := t
    exact ⟨rfl,Nat.add_le_add_left hb _⟩

end LightEFTSpanners.Pack.Meter
