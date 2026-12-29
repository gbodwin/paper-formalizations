import LightEFTSpanners.CorrectedBinaryArithmetic

/-! An addressable matrix and two rows of distance registers.
The matrix entry supplies the edge tag and the two weight magnitudes.
Charge the initial distance lookup, then six slots per position for
matrix and vector reads, addition, comparison, conditional copying and
loop control. Unused slots are paid in full. -/
namespace LightEFTSpanners.Raw.Binary
open RationalDistance
variable {n W b : ℕ}

abbrev Cell := Option Fraction
abbrev Line (n : ℕ) := Vector Cell n
abbrev Matrix (n : ℕ) := Vector (Line n) n

def cell (x : Option ℚ) := x.map encode

def matrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Key n → ℚ) : Matrix n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if G.Adj u v then some (encode (w s(u,v))) else none

def line (xs : Vector (Option ℚ) n) : Line n := xs.map cell

def relax (W : ℕ) (x y : Cell) : Cell :=
  match x, y with
  | some a, some d => some (plus W a d).1
  | _, _ => none

def lower : Cell → Cell → Cell
  | none, y => y
  | x, none => x
  | some x, some y => some (if compareLE x y then x else y)

def scan (W : ℕ) (M : Matrix n) (d : Line n) (u : Fin n) :
    List (Fin n) → Cell × ℕ :=
  List.rec (d[u.val],arithmeticFee W) (fun v _ r =>
    let c := relax W M[u.val][v.val] d[v.val]
    (lower c r.1,r.2+6*arithmeticFee W))

theorem lower_eq (x y : Option ℚ) :
    lower (cell x) (cell y) = cell (best x y) := by
  cases x <;> cases y <;> simp only [cell,Option.map_some,Option.map_none,best,lower]
  rename_i x y
  by_cases h : x ≤ y
  · rw [ite_eq_left ((compareLE_spec x y).mpr h),min_eq_left h]
  · rw [ite_eq_right (mt (compareLE_spec x y).mp h),min_eq_right (le_of_not_ge h)]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Key n → ℚ)
    (hw : ∀ e, Fits W (w e)) (d : Vector (Option ℚ) n)
    (hd : ∀ v : Fin n, entryFits W d[v.val])
include hw hd

theorem relax_eq (u v : Fin n) :
    relax W (matrix G w)[u.val][v.val] (line d)[v.val] = cell (candidate G w d u v) := by
  simp only [matrix,line,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta,candidate]
  split
  · cases he : d[v.val] with
    | none => rfl
    | some x =>
      simp only [cell,Option.map_some,relax,(plus_spec (hw _) (hd v x he)).1]
  · rfl

theorem scan_spec (u : Fin n) (l : List (Fin n)) :
    let r := scan W (matrix G w) (line d) u l
    let z := scanWork G w d u l
    r.1 = cell z.1 ∧ r.2 = z.2 * arithmeticFee W := by
  induction l with
  | nil => simp [scan,scanWork_nil,line]
  | cons v vs ih =>
    obtain ⟨hv,hc⟩ := ih
    rw [scanWork_cons]
    change lower (relax W _ _) (scan W (matrix G w) (line d) u vs).1 = _ ∧
      (scan W (matrix G w) (line d) u vs).2 + 6*arithmeticFee W = _
    rw [relax_eq G w hw d hd,hv,lower_eq,hc]
    exact ⟨rfl,(Nat.add_mul _ _ _).symm⟩

def sweep (W : ℕ) (M : Matrix n) (d : Line n) : Line n × ℕ :=
  let rows := Vector.ofFn fun u => scan W M d u (List.finRange n)
  (rows.map Prod.fst,(∑ u : Fin n, (rows[u.val]).2)+n*arithmeticFee W)

theorem sweep_spec :
    let r := sweep W (matrix G w) (line d)
    let z := stepWork G w d
    r.1 = line z.1 ∧ r.2 = z.2 * arithmeticFee W := by
  constructor
  · apply Vector.ext
    intro i hi
    simp only [sweep,stepWork,line,Vector.getElem_map,Vector.getElem_ofFn]
    exact (scan_spec G w hw d hd ⟨i,hi⟩ _).1
  · simp only [sweep,stepWork,Vector.getElem_ofFn,Fin.eta,add_mul,Finset.sum_mul]
    exact congrArg (· + n*arithmeticFee W) (Finset.sum_congr rfl fun u _ =>
      (scan_spec G w hw d hd u _).2)

end LightEFTSpanners.Raw.Binary
