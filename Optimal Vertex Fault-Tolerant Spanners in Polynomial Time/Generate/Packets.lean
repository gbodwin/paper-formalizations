import Generate.Keys
import PolynomialVFT.DistinctFamily
namespace PolynomialVFT.Generate
open Separate

/-- An executable descriptor generator. Numeric inputs to atKey are below countKeys. -/
structure Factory where
  countKeys : ℕ
  atKey : ℕ → Code

def save (g : Factory) := ((List.range g.countKeys).map g.atKey).toArray

theorem saved (g : Factory) (i : Fin g.countKeys) :
    (save g)[i.val]? = some (g.atKey i.val) := by simp [save,i.isLt]

def dig (q x : ℕ) : ℕ → ℕ
  | 0 => x % q
  | i+1 => dig q (x/q) i

def packet (q m x : ℕ) := Vector.ofFn (fun i : Fin m => dig q x i.val)

def markers (q m : ℕ) (kern : ℕ → Kernel) : Factory :=
  ⟨q^m*q,fun a => .marked (kern (a/q)) (a%q) m (packet q m (a/q))⟩

def rotations (q L K : ℕ) (kern : ℕ → Kernel) : Factory :=
  ⟨K,fun i =>
    let k := kern i
    let b := (q - (k.run L (stages L) q 0).1 % q) % q
    .rotated k b (q/40) 40 (packet (q/40) 40 i)⟩

def finish (n q B L K : ℕ) (kern : ℕ → Kernel) : Factory :=
  if 4096 ≤ q ∧ B ≤ q ∧ L ≤ q^4 then rotations q L K kern
  else
    let m := Nat.log q (4*B*K) + 1
    if m*q < n then markers q m (fun i => kern (i%K))
    else markers q ((n-1)/q) (fun _ => .low)

def kernel (p r : ℕ) (i : ℕ) : Kernel :=
  let t := r*r
  let u := r*t
  let j := i%u
  let k := j%t
  .poly p r (i/u) (j/t) (k/r) (k%r)

def factory (n q B : ℕ) : Factory :=
  if n ≤ q ∨ q = 1 then ⟨1,fun _ => .plain .low⟩ else
    let L := Nat.log 2 n + 1
    let p := (search (4*q*(4*B)*L)).1
    let r := (search (8*q*(4*B)*stages L)).1
    finish n q B L (p*(r*(r*r))) (kernel p r)

variable {V I : Type} [Fintype V] {q m B M : ℕ} [NeZero q]

def Encodes (rank : V ≃ Fin (Fintype.card V)) (B : ℕ) (k : Kernel) (h : V → ZMod q) :=
  k.small (depth V) (stages (depth V)) q B ∧ ∀ x,
    ((k.run (depth V) (stages (depth V)) q (rank x).val).1 : ZMod q) = h x

def Delivers (rank : V ≃ Fin (Fintype.card V)) (q B M : ℕ) [NeZero q] (g : Factory) :=
  ∃ (J : Type) (_ : Fintype J) (h : J → V → ZMod q) (e : J ≃ Fin g.countKeys),
    0 < g.countKeys ∧ g.countKeys ≤ M ∧ Function.Injective h ∧ Good h B ∧
    (∀ i y, count (fun x => h i x = y) ≤ Fintype.card V/q+1) ∧
    ∀ i, let c := g.atKey (e i).val
         c.small (depth V) (stages (depth V)) q B M ∧ ∀ x,
          ((c.run (depth V) (stages (depth V)) q (rank x).val).1 : ZMod q) = h i x

omit [NeZero q] in
theorem dig_spec (q m x : ℕ) (i : Fin m) : dig q x i.val = (digits q m x i).val := by
  induction m generalizing x with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => simp [digits,dig,ZMod.val_natCast]
    | succ j => simp [digits,dig,ih]

theorem word_spec (w : Word m q) :
    packet q m ((Separate.number q m).symm w).val = vector w := by
  have h : digits q m ((Separate.number q m).symm w).val = w :=
    (Separate.number q m).apply_symm_apply w
  simp only [packet,vector,dig_spec,h]

theorem produce_marked (rank : V ≃ Fin (Fintype.card V)) (h : Word m q → V → ZMod q)
    (hq : 1 < q) (kern : ℕ → Kernel)
    (hc : ∀ w, Encodes rank B (kern ((Separate.number q m).symm w).val) (h w))
    (hl : Local rank h) (ha : active rank h m B) (hn : m*q < Fintype.card V)
    (hM : q^m*q ≤ M) : Delivers rank q B M (markers q m kern) := by
  let e := combine (Separate.number q m).symm (serial q)
  have hm := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hq m).trans
      ((Nat.le_mul_of_pos_right _ (NeZero.pos q)).trans hM))
  have hp := NeZero.pos q
  refine ⟨_,_,mark rank h,e,show 0 < q^m*q by positivity,hM,Separate.recover rank h hn,
    marker_good rank h hl ha,local_bound (local_mark rank h hl),?_⟩
  intro j
  have hu := unpack (Separate.number q m).symm (serial q) j hp
  dsimp only [markers,e]
  erw [hu.1,hu.2,word_spec]
  refine ⟨⟨(hc j.1).1,j.2.val_lt,hm,fit _⟩,fun x => ?_⟩
  change ((Code.run _ _ _ _ (.marked _ j.2.val _ _)).1 : ZMod q) = _
  simp only [Code.run,ZMod.natCast_mod,mark]
  split <;> simp [vector,(hc j.1).2]

end PolynomialVFT.Generate
