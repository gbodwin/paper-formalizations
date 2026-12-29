import ClippedJob
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def scale (D : Meter.Dim) := Meter.frontSize D + Meter.bits D + 16
theorem room (D : Meter.Dim) :
    16 ≤ scale D ∧ D.n+1 ≤ scale D ∧ D.m+1 ≤ scale D ∧ D.q+2 ≤ scale D ∧
    Meter.lifted D * Meter.lifted D + 1 ≤ scale D ∧
    D.b+(Meter.lifted D * Meter.lifted D + 1) ≤ scale D := by
  unfold scale Meter.frontSize Meter.bits Meter.input
  dsimp only
  omega

theorem power {a z : ℕ} (h : a ≤ z) (hz : 1 ≤ z) (k : ℕ) (hk : 1 ≤ k) : a ≤ z^k :=
  h.trans (by simpa using Nat.pow_le_pow_right hz hk)

def sweep {α β : Type} (step : α → β → β × ℕ) (base : β) : List α → β × ℕ :=
  List.rec (base,0) fun a _ z => let u := step a z.1; (u.1,z.2+u.2)

theorem sweep_spec {α β : Type} (step : α → β → β × ℕ) (base : β)
    (c : ℕ) (h : ∀ a x, (step a x).2 ≤ c) (l : List α) :
    (sweep step base l).1 = l.foldr (fun a x => (step a x).1) base ∧
    (sweep step base l).2 ≤ l.length*c := by
  induction l with
  | nil => simp [sweep]
  | cons a l ih =>
    change (step a (sweep step base l).1).1 = _ ∧
      (sweep step base l).2 + (step a (sweep step base l).1).2 ≤ _
    rw [List.length_cons,Nat.succ_mul,List.foldr_cons,ih.1]
    exact ⟨rfl,add_le_add ih.2 (h _ _)⟩

def tally (d : Rows n m) (B : Ids m) (e : Fin m) :=
  ((List.finRange m).filter (fun j => decide (j ∈ B ∧ j ≠ e ∧ d.key j = d.key e ∧
    d.cost j ≤ d.cost e))).length

theorem tally_spec (d : Rows n m) (B : Ids m) (e : Fin m) :
    tally d B e = (d.backups B e).card := by
  unfold tally
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext j
  simp [Rows.backups,and_assoc,and_left_comm]

def clipStep (d : Rows n m) (q : ℕ) (e : Fin m) (B : Ids m) : Ids m × ℕ :=
  if e ∈ B then
    let test := tally d B e
    (if q < test then B.erase e else B, 8 + 12*m)
  else (B,4)

def clip (d : Rows n m) (A : Ids m) (q : ℕ) :=
  sweep (clipStep d q) A (List.finRange m)

theorem clip_spec (d : Rows n m) (A : Ids m) (q : ℕ) :
    (clip d A q).1 = d.clipped A q ∧ (clip d A q).2 ≤ m*(8+12*m) := by
  have hc := sweep_spec (clipStep d q) A (8+12*m)
    (by intro e B;unfold clipStep;split <;> simp;omega) (List.finRange m)
  rw [List.length_finRange] at hc
  refine ⟨?_,hc.2⟩
  unfold clip Rows.clipped
  rw [hc.1]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons,ih,Rows.clipList_cons]
    by_cases h : e ∈ d.clipList q A l <;> simp [clipStep,h,tally_spec]

def clipCharge (d : Rows n m) (A : Ids m) (q b : ℕ) :=
  let s := Meter.input n m b q
  (8*s + (clip d A q).2) * heavy (2*s+1)

theorem clip_bound (d : Rows n m) (A : Ids m) (q b : ℕ) :
    clipCharge d A q b ≤ 64*(Meter.input n m b q+1)^6 := by
  let s := Meter.input n m b q
  have hm : m ≤ s := by unfold s Meter.input;omega
  have hh := (clip_spec d A q).2.trans (show m*(8+12*m) ≤ s*(8+12*s) by gcongr)
  calc
    _ ≤ (8*s+s*(8+12*s))*heavy (2*s+1) := Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _)
    _ ≤ 64*(s+1)^6 := by
      have hs : 2 ≤ s := by unfold s Meter.input digits;omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
      rw [hk]
      unfold heavy move
      ring_nf
      omega

def initialCharge (n m b q : ℕ) :=
  let s := Meter.input n m b q
  (s+1)*move s
theorem initial_bound (n m b q : ℕ) : initialCharge n m b q ≤ Meter.initial n m b q := by
  unfold initialCharge Meter.initial move
  dsimp only
  generalize Meter.input n m b q = s
  nlinarith [Nat.zero_le (s^3)]

end LightEFTSpanners.NativeWeighted.Layers.Tariff
