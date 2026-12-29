import LightEFTSpanners.CorrectedDirectTape

/-! Check rejection on every reserved word, including ineligible hosts.
Read both orientations at the same unordered address. The second read
incurs a charge but consumes no fresh random bits. -/
namespace LightEFTSpanners.Raw.Binary
open Fair
variable {n b m d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- A paid traversal. The two fields are eager, including after failure. -/
def allWork {α : Type} (fee : ℕ) (checkOne : α → Bool × ℕ) : List α → Bool × ℕ :=
  List.rec (true,fee) (fun x _ r =>
    let z := checkOne x
    (z.1 && r.1,z.2+r.2+fee))

theorem allWork_spec {α : Type} (fee : ℕ) (checkOne : α → Bool × ℕ) (k : ℕ)
    (h : ∀ x, (checkOne x).2 = k*fee) (xs : List α) :
    ((allWork fee checkOne xs).1 = true ↔ ∀ x ∈ xs, (checkOne x).1 = true) ∧
    (allWork fee checkOne xs).2 = (1+xs.length*(k+1))*fee := by
  induction xs with
  | nil => simp [allWork]
  | cons x xs ih =>
    obtain ⟨ha,hc⟩ := ih
    have he : allWork fee checkOne (x::xs) =
        ((checkOne x).1 && (allWork fee checkOne xs).1,
         (checkOne x).2 + (allWork fee checkOne xs).2 + fee) := rfl
    rw [he]
    simp only [Bool.and_eq_true,ha,h,hc,List.length_cons,List.forall_mem_cons]
    exact ⟨trivial,by ring⟩

def pairScan (f fee : ℕ) (row : Key n → Word b) : Bool × ℕ :=
  allWork fee (fun u : Fin n =>
    allWork fee (fun v : Fin n => ((toss f b).ok (row s(u,v)),8*fee))
      (List.finRange n)) (List.finRange n)

def scanTape (f fee : ℕ) (js : List J) (x : TapeWords (Fin n) J m b d) :=
  allWork fee (fun i : Fin d =>
    allWork fee (fun j => allWork fee (fun t : Fin m => pairScan f fee (x i j t))
      (List.finRange m)) js) (List.finRange d)

def pairSlots (n : ℕ) := 1+n*((1+n*(8+1))+1)
def scanSlots (n d j m : ℕ) := 1+d*((1+j*((1+m*(pairSlots n+1))+1))+1)

theorem pairScan_spec (f fee : ℕ) (row : Key n → Word b) :
    ((pairScan f fee row).1 = true ↔ ∀ e, (toss f b).ok (row e) = true) ∧
      (pairScan f fee row).2 = pairSlots n * fee := by
  have hu := fun u : Fin n => allWork_spec fee
    (fun v : Fin n => ((toss f b).ok (row s(u,v)),8*fee)) 8 (fun _ => rfl) (List.finRange n)
  have h := allWork_spec fee (fun u : Fin n =>
    allWork fee (fun v : Fin n => ((toss f b).ok (row s(u,v)),8*fee)) (List.finRange n))
    (1+n*(8+1)) (fun u => by simpa only [List.length_finRange] using (hu u).2) (List.finRange n)
  refine ⟨h.1.trans ?_,by simpa only [List.length_finRange,pairSlots,pairScan] using h.2⟩
  simp only [List.mem_finRange,forall_true_left,fun u => (hu u).1]
  exact ⟨fun hh e => by obtain ⟨u,v⟩ := e; exact hh u v,fun hh u v => hh s(u,v)⟩

theorem scanTape_spec (f fee : ℕ) (js : List J) (hj : ∀ j, j ∈ js) (l : List (Key n))
    (x : TapeWords (Fin n) J m b l.length) :
    (scanTape f fee js x).1 = (decode J f m b l).ok x ∧
    (scanTape f fee js x).2 = scanSlots n l.length js.length m * fee := by
  have hm := fun i j => allWork_spec fee (fun t => pairScan f fee (x i j t))
    (pairSlots n) (fun t => (pairScan_spec f fee (x i j t)).2) (List.finRange m)
  have hh := fun i => allWork_spec fee (fun j =>
    allWork fee (fun t => pairScan f fee (x i j t)) (List.finRange m))
      (1+m*(pairSlots n+1)) (fun j => by simpa only [List.length_finRange] using (hm i j).2) js
  have hs := allWork_spec fee (fun i =>
    allWork fee (fun j => allWork fee (fun t => pairScan f fee (x i j t))
      (List.finRange m)) js) (1+js.length*((1+m*(pairSlots n+1))+1))
      (fun i => (hh i).2) (List.finRange l.length)
  refine ⟨Bool.eq_iff_iff.mpr (hs.1.trans ?_),?_⟩
  · simp only [List.mem_finRange,forall_true_left,fun i => (hh i).1,hj,fun i j => (hm i j).1,
      fun row => (pairScan_spec f fee row).1,decode,fresh,draw,Decoder.map,
      Decoder.batch,decide_eq_true_eq]
  · simpa only [List.length_finRange,scanSlots,scanTape] using hs.2

end LightEFTSpanners.Raw.Binary
