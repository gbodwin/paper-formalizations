import LightEFTSpanners.CorrectedInputWidth
import Mathlib.Data.Sym.Card

/-! Implementation-level interface to the two preprocessing algorithms.
The total work field adds the charges returned by the actual producers.
Their correctness and polynomial cost require separate proofs. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts CorrectedRuntime FiniteProbability
variable {n q : ℕ}

structure Front (n : ℕ) where
  seed : List (Row n) → ℕ → SeedData n × ℕ
  pack : List (Row n) → Finset (Key n) → (q : ℕ) → Forests n (q+1) × ℕ

/-- The conditions quantify over rows with no prepared data and apply
only when saturation did not already decide the instance. -/
def Front.Contract (P : Front n) (time : List (Row n) → ℕ → ℕ) : Prop :=
  ∀ (xs : List (Row n)), Valid xs → ∀ q, q+2 < n →
    let z := P.seed xs q
    let t := P.pack xs z.1.1 q
    seedOK xs q z.1 ∧
      CorrectedVoting.Packing (graph xs) (LightSpanners.edgeGraph z.1.1) (family t.1) ∧
      (∀ i, (t.1 i).length ≤ xs.length) ∧ z.2+t.2 ≤ time xs q

structure Job (n : ℕ) where
  J : Type
  fi : Fintype J
  de : DecidableEq J
  m : ℕ
  w : ℕ
  d : ℕ
  run : TapeWords (Fin n) J m w d → Report n

abbrev Job.Source (a : Job n) := TapeWords (Fin n) a.J a.m a.w a.d

def Job.bits (a : Job n) :=
  let _ := a.fi
  cells (Fin n) a.J a.m a.d * a.w

def Job.output (a : Job n) (x : a.Source) :=
  let r := a.run x
  if r.accepted then some r.rows else none

noncomputable def Job.failure (a : Job n) (P : List (Row n) → Prop) : ℝ :=
  let _ := a.fi
  let _ := a.de
  (tapeLaw (Fin n) a.J a.m a.w a.d).prob (fun x =>
    (a.run x).accepted ≠ true ∨ ¬ P (a.run x).rows)

theorem Job.output_iff (a : Job n) (x : a.Source) (P : List (Row n) → Prop) :
    (∃ ys, a.output x = some ys ∧ P ys) ↔ (a.run x).accepted = true ∧ P (a.run x).rows := by
  simp only [Job.output]
  split <;> simp_all

@[instance_reducible] def tableIndex (es : Forests n (q+1)) (js : List (Index es))
    (hj : js = indices es) : Fintype (Index es) :=
  ⟨⟨(js : Multiset (Index es)),hj.symm ▸ indices_nodup es⟩,
    fun j => Multiset.mem_coe.mpr (hj.symm ▸ indices_all es j)⟩

def scheduled (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (front f h k s b : ℕ) (eps : ℚ) (cs : List (Key n) × ℕ)
    (tables : List (Index es × Tables n)) (js : List (Index es))
    (fi : Fintype (Index es)) (slots : ℕ) : Job n :=
  let w := Fair.width n f s slots
  ⟨Index es,fi,indexEq es,reps n (s+1),w,cs.1.length,
    fun x =>
      let z' := executePrepared xs b z es cs tables js (slots*w) f h k s eps x
      {z' with work := front+z'.work}⟩

/-- Cache the sorted records and labelled tables before sizing the tape.
Count unordered keys by the triangular formula, including the diagonal. -/
def active (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (front f h k s : ℕ) (eps eta : ℚ) : Job n :=
  let cs := candidates xs (seedKeys xs z)
  let b := precision xs f k s eps eta
  let tables := compileTables b es
  let js := tables.map Prod.fst
  let fi := tableIndex es js (labels_eq (precision_fits xs f k s eps eta).1.1 es)
  let slots := ((n+1)*n/2) * reps n (s+1) * js.length * cs.1.length
  scheduled xs z es front f h k s b eps cs tables js fi slots

/-- The shared-buffer implementation realizes the original dependent job,
including the source, the result and work on every tape. -/
theorem active_eq (xs : List (Row n)) (z : SeedData n) (es : Forests n (q+1))
    (front f h k s : ℕ) (eps eta : ℚ) :
    active xs z es front f h k s eps eta =
      (let _ := finiteIndex es
       let d := (order xs z).length
       let b := precision xs f k s eps eta
       ⟨Index es,finiteIndex es,indexEq es,reps n (s+1),wordWidth n f s (Index es) d,d,
         fun x =>
           let z' := execute xs b z es f h k s eps x
           {z' with work := front+z'.work}⟩ : Job n) := by
  let _ := finiteIndex es
  let b := precision xs f k s eps eta
  let tables := compileTables b es
  let js := tables.map Prod.fst
  have hj : js = indices es := labels_eq (precision_fits xs f k s eps eta).1.1 es
  have hi : js.length = Fintype.card (Index es) := by
    rw [hj]
    exact (Multiset.coe_card _).symm
  have hk : (n+1)*n/2 = Fintype.card (Key n) := by
    rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel]
  dsimp only [active]
  rw [show tableIndex es js hj = finiteIndex es from Subsingleton.elim _ _,hi,hk]
  rfl

def deterministicJob (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) : Job n :=
  let b := precision xs f k s eps eta
  let fee := arithmeticFee (Binary.width n b)
  ⟨Fin 0,inferInstance,inferInstance,0,0,0,
    fun _ => ⟨true,xs,(setupSlots n xs.length s+outputSlots xs.length)*fee⟩⟩

def job (P : Front n) (xs : List (Row n)) (q f h k s : ℕ) (eps eta : ℚ) : Job n :=
  if n ≤ q+2 then deterministicJob xs f k s eps eta else
    let z := P.seed xs q
    let t := P.pack xs z.1.1 q
    active xs z.1 t.1 (z.2+t.2) f h k s eps eta

def safeJob (P : Front n) (xs : List (Row n)) (q f h k s : ℕ) (eps eta : ℚ) :=
  if validate xs then some (job P xs q f h k s eps eta) else none

theorem safeJob_spec (P : Front n) (xs : List (Row n)) (q f h k s : ℕ) (eps eta : ℚ) :
    (safeJob P xs q f h k s eps eta = none ↔ ¬Valid xs) ∧
    (Valid xs → safeJob P xs q f h k s eps eta = some (job P xs q f h k s eps eta)) := by
  by_cases hv : Valid xs <;> simp [safeJob,hv]

def overhead (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) :=
  afterProducers n xs.length (precision xs f k s eps eta) s xs.length

def Outcome (xs : List (Row n)) (R : SimpleGraph (Fin n)) (f k : ℕ)
    (eps : ℚ) (L : ℝ) (ys : List (Row n)) : Prop :=
  Valid ys ∧ ys.Sublist xs ∧
  IsEFTSpanner (graph xs) (graph ys) (realWeight xs) (introStretch eps k:ℝ) f ∧
  competitiveLightness (graph ys) R (realWeight xs) ≤ L

def Verified (xs : List (Row n)) (q f k s : ℕ) (eps : ℚ) (L : ℝ)
    (limit : ℕ) (A : Job n) : Prop :=
  introStretch eps k ≤ (1+2*eps)*(2*k-1) ∧
  A.bits ≤ bitBound n xs.length s ∧
  (∀ x, (A.run x).work ≤ limit) ∧
  ∃ R, IsMinimumFTPreserver (graph xs) R (realWeight xs) q ∧
    A.failure (Outcome xs R f k eps L) ≤ ((n:ℝ)^s)⁻¹

end LightEFTSpanners.Raw.Binary
