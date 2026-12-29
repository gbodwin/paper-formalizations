import VFTEmulators.TrialScale
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {n d k : ℕ}
local notation "N" => Fintype.card V

abbrev Chunk (n k d : ℕ) := Fin (cells n k) × (Fin (k*2^depth n k) → Fin d)
abbrev Random (V : Type) [Fintype V] (k d : ℕ) := Group V k → Chunk (Fintype.card V) k d

def joinDigits (n k d : ℕ) : Chunk n k d ≃ Fin (alphabet n k d) :=
  ((Equiv.refl _).prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def encode (V : Type) [Fintype V] (k d : ℕ) :
    Random V k d ≃ Seed V k (alphabet (Fintype.card V) k d) :=
  Equiv.piCongrRight fun _ => joinDigits _ _ _

theorem head_digit (hd : 0 < d) (a : Chunk n k d) :
    (joinDigits n k d a).val / bottom d k (depth n k) = a.1.val := by
  let R := bottom d k (depth n k)
  have p : 0 < R := by unfold R bottom;positivity
  change (finProdFinEquiv (a.1,(finFunctionFinEquiv a.2 : Fin R))).val / R = _
  change ((finFunctionFinEquiv a.2).val + R*a.1.val) / R = _
  rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (show (finFunctionFinEquiv a.2).val < R from (finFunctionFinEquiv a.2).isLt),zero_add]

def readLazy (i : Fin k) (m : ℕ) (a : Chunk n k d) :=
  let cut := grid (d^i.val) (cells n k) (depth n k) m
  if a.1.val < cut then (true,false)
  else if cut + 3^depth n k ≤ a.1.val then (false,false)
  else
    let rest := (finFunctionFinEquiv a.2).val
    let x := rest + d^(k*2^depth n k)*a.1.val
    (decide (x < stopAt d k (depth n k) (cells n k) i m),true)

theorem lazy_exact (hd : 0 < d) (a : Chunk n k d) (i : Fin k) (m : ℕ) :
    (readLazy i m a).1 = exactRule n d k i m (joinDigits n k d a) ∧
    ((readLazy i m a).2 = true ↔ wide n d i m (joinDigits n k d a)) := by
  have val : (joinDigits n k d a).val =
      (finFunctionFinEquiv a.2).val + d^(k*2^depth n k)*a.1.val := rfl
  simp only [readLazy,exactRule,exactDraw,wide,head_digit hd a]
  rw [val]
  split_ifs <;> simp <;> omega

def request (b : ℕ) (z : Random V k d) (a : Group V k) (h : History V) :=
  readLazy a.2.2 (total h a.1 b a.2.1.2 a.2.1.1 a.2.2.val) (z a)

def lazyAsk (b : ℕ) (z : Random V k d) : Ask V k :=
  fun a h => (request b z a h).1

theorem lazy_eq (hd : 0 < d) (b : ℕ) (z : Random V k d) :
    lazyAsk b z = quick b (exactRule N d k) (encode V k d z) := by
  funext a h
  exact (lazy_exact hd (z a) a.2.2 _).1

theorem no_extra (hd : 0 < d) (b : ℕ) (z : Random V k d)
    (ok : encode V k d z ∉ delay V k d) (a : Group V k) (h : History V) :
    (request b z a h).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro slow
  rw [request,total_eq] at slow
  exact fast_path _ ok a _ (depth_ok _ (multiplicity a b h)) ((lazy_exact hd _ _ _).2.mp slow)

theorem lazy_law (X : Input V) (f b : ℕ) (hd : 0 < d) (P : Graph V → Prop) :
    avg (fun z : Random V k d => ind (P (scan X f (lazyAsk b z)))) =
    avg (fun t : Length.Tape V d k =>
      ind (P (Inter.prefixOnline X f k b d (full hd t)))) := by
  apply Eq.trans _ (same_law X f b hd P)
  simp_rw [lazy_eq hd]
  unfold avg
  rw [Fintype.card_congr (encode V k d)]
  exact congrArg (fun x => x / (Fintype.card (Seed V k (alphabet N k d)):ℚ))
    (Equiv.sum_comp (encode V k d) (fun u => ind (P (scan X f (quick b (exactRule N d k) u)))))
end
end VFTEmulators.Stream
