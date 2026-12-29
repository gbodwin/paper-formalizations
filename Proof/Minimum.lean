import Sweeps
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def answer (S : Finset ℚ) := if h : S.Nonempty then some (S.min' h) else none
def update (a : ℚ) (x : Option ℚ) := some (min a (x.getD a))

theorem insert_answer (a : ℚ) (S : Finset ℚ) :
    update a (answer S) = answer (insert a S) := by
  by_cases h : S.Nonempty
  · simp [answer,h,update,min'_insert a S h]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [answer,update]

def accept (d : Rows n m) (S : Ids m) (e : Fin m) (x : Option ℚ) :=
  if e ∈ S then (update (d.cost e) x, (12:ℕ)) else (x,6)

def lookup (d : Rows n m) (S : Ids m) :=
  sweep (accept d S) none (List.finRange m)

theorem lookup_spec (d : Rows n m) (S : Ids m) :
    (lookup d S).1 = answer (S.image d.cost) ∧ (lookup d S).2 ≤ m*12 := by
  have hh := sweep_spec (accept d S) none 12 (by intro e x;unfold accept;split <;> simp)
    (List.finRange m)
  rw [List.length_finRange] at hh
  refine ⟨hh.1.trans ?_,hh.2⟩
  have h : ∀ l : List (Fin m),
      l.foldr (fun e x => (accept d S e x).1) none =
        answer ((l.toFinset ∩ S).image d.cost) := by
    intro l
    induction l with
    | nil => simp [answer]
    | cons e l ih =>
      rw [List.foldr_cons,ih,List.toFinset_cons]
      by_cases he : e ∈ S
      · have h' : insert e l.toFinset ∩ S = insert e (l.toFinset ∩ S) := by
          ext j;by_cases hj : j = e <;> simp [hj,he]
        simp [accept,he,h',insert_answer]
      · have h' : insert e l.toFinset ∩ S = l.toFinset ∩ S := by
          ext j;by_cases hj : j = e <;> simp [hj,he]
        simp [accept,he,h']
  rw [h,show (List.finRange m).toFinset ∩ S = S by ext;simp]

def rowPrice (p : Ports n m N) (d : Rows n m) (A : Ids m) (k : Key N) :=
  let v := lookup d (A.filter (fun e => p.key e = k))
  let u := lookup d A
  (v.1.getD (u.1.getD 1 / ((N:ℚ)*N+1)), v.2+u.2+12)

theorem row_spec (p : Ports n m N) (d : Rows n m) (A : Ids m) (k : Key N) :
    (rowPrice p d A k).1 = p.price d A k ∧ (rowPrice p d A k).2 ≤ 24*m+12 := by
  obtain ⟨hv,hv'⟩ := lookup_spec d (A.filter (fun e => p.key e = k))
  obtain ⟨hu,hu'⟩ := lookup_spec d A
  unfold rowPrice Ports.price Ports.low
  dsimp only
  rw [hv,hu]
  constructor
  · unfold answer;split_ifs <;> rfl
  · omega

end LightEFTSpanners.NativeWeighted.Layers.Tariff
