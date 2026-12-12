import LightEFTSpanners.CorrectedMeasuredAlgorithms
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A uniform polynomial for post-producer overhead, with coefficients
independent of the graph and parameters. The size variable counts
vertices, rows, numeric confidence and the maximum input bit length. -/
namespace LightEFTSpanners.Raw.Binary
open Polynomial Fair
variable {A : Type} {size f g : A → ℕ}

def BoundedByPoly (size f : A → ℕ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ a, f a ≤ P.eval (size a)

namespace BoundedByPoly

theorem base (h : ∀ a, f a ≤ size a) : BoundedByPoly size f :=
  ⟨X,fun a => by simpa using h a⟩

theorem const (size : A → ℕ) (c : ℕ) : BoundedByPoly size (fun _ => c) :=
  ⟨C c,fun a => by simp⟩

theorem mono (hg : BoundedByPoly size g) (h : ∀ a, f a ≤ g a) : BoundedByPoly size f := by
  obtain ⟨P,hP⟩ := hg
  exact ⟨P,fun a => (h a).trans (hP a)⟩

theorem add (hf : BoundedByPoly size f) (hg : BoundedByPoly size g) :
    BoundedByPoly size (fun a => f a + g a) := by
  obtain ⟨P,hp⟩ := hf
  obtain ⟨Q,hq⟩ := hg
  exact ⟨P+Q,fun a => by rw [eval_add]; exact Nat.add_le_add (hp a) (hq a)⟩

theorem mul (hf : BoundedByPoly size f) (hg : BoundedByPoly size g) :
    BoundedByPoly size (fun a => f a * g a) := by
  obtain ⟨P,hp⟩ := hf
  obtain ⟨Q,hq⟩ := hg
  exact ⟨P*Q,fun a => by rw [eval_mul]; exact Nat.mul_le_mul (hp a) (hq a)⟩

theorem pow (k : ℕ) (hf : BoundedByPoly size f) :
    BoundedByPoly size (fun a => f a ^ k) := by
  obtain ⟨P,hp⟩ := hf
  exact ⟨P^k,fun a => by rw [eval_pow]; exact Nat.pow_le_pow_left (hp a) k⟩

theorem log2 (hf : BoundedByPoly size f) :
    BoundedByPoly size (fun a => (f a).log2) :=
  hf.mono fun _ => Nat.log2_le_self _

end BoundedByPoly

structure Size where
  n : ℕ
  m : ℕ
  b : ℕ
  s : ℕ

def Size.total (x : Size) := x.n + x.m + x.b + x.s + 1

private theorem size_n : BoundedByPoly Size.total Size.n := .base (fun x => by unfold Size.total; omega)
private theorem size_m : BoundedByPoly Size.total Size.m := .base (fun x => by unfold Size.total; omega)
private theorem size_b : BoundedByPoly Size.total Size.b := .base (fun x => by unfold Size.total; omega)
private theorem size_s : BoundedByPoly Size.total Size.s := .base (fun x => by unfold Size.total; omega)

private theorem bits : BoundedByPoly Size.total (fun x => bitBound x.n x.m x.s) := by
  unfold bitBound slotBound
  dsimp only
  with_reducible
    repeat'
      first
      | exact size_n
      | exact size_m
      | exact size_b
      | exact size_s
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

set_option maxHeartbeats 2000000 in
private theorem slots : BoundedByPoly Size.total (fun x => totalSlots x.n x.m x.s x.m) := by
  unfold totalSlots setupSlots forestSlots rootSlots maskSlots drawSlots frameSlots scanSlots
    pairSlots loopSlots updateSlots tallySlots voteSlots checkSlots buildSlots outputSlots CorrectedRuntime.distanceBudget
  dsimp only
  with_reducible
    repeat'
      first
      | exact size_n
      | exact size_m
      | exact size_b
      | exact size_s
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem alloc : BoundedByPoly Size.total (fun x => arena x.n x.m x.s) := by
  unfold arena
  with_reducible
    repeat'
      first
      | exact size_n
      | exact size_m
      | exact size_s
      | exact slots
      | exact bits
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem cap : BoundedByPoly Size.total (fun x => capacity x.n x.m x.b x.s) := by
  refine BoundedByPoly.mono ?_ (fun x => capacity_bound x.n x.m x.b x.s)
  unfold slotBound
  with_reducible
    repeat'
      first
      | exact size_n
      | exact size_m
      | exact size_s
      | exact size_b
      | exact alloc
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem width_cost : BoundedByPoly Size.total
    (fun x => Binary.width x.n (capacity x.n x.m x.b x.s)) := by
  unfold Binary.width space distanceWidth
  with_reducible
    repeat'
      first
      | exact size_n
      | exact cap
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.log2

private theorem fees : BoundedByPoly Size.total
    (fun x => arithmeticFee (Binary.width x.n (capacity x.n x.m x.b x.s))) := by
  unfold arithmeticFee heavy move scratch
  dsimp only
  with_reducible
    repeat'
      first
      | exact width_cost
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

theorem uniform_overhead :
    ∃ P : Polynomial ℕ, ∀ n (xs : List (Row n)) f k s eps eta,
      overhead xs f k s eps eta ≤ P.eval (n + xs.length + inputBits xs f k eps eta + s + 1) := by
  obtain ⟨P,hP⟩ := bits.add (slots.mul fees)
  exact ⟨P,fun n xs f k s eps eta => hP ⟨n,xs.length,inputBits xs f k eps eta,s⟩⟩

end LightEFTSpanners.Raw.Binary
