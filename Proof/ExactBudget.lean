import ExactRecords
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open Meter Tariff Polynomial
def front (D : Dim) := frontSize D+D.b*D.m+2
def initTiny (D : Dim) := (16*scale D^2)*arithmeticFee (16*scale D^2)
def overhead (D : Dim) :=
  initTiny D + (D.q+1)*(D.m*Sampler.capTest (bits D)) +
  (16*(D.q+1)*(D.m+1))*arithmeticFee (Sampler.register (bits D))

theorem bits_room (D : Dim) :
    let z := scale D
    let N := lifted D
    D.b+(N*N+1)+D.b*D.m+2 ≤ 16*z^2 ∧
    8+4*exponent N D.b D.m ≤ 16*z^2 := by
  intro z N
  obtain ⟨hz,_,hm,_,_,hb⟩ := room D
  change 16 ≤ z at hz
  have hh : D.b*D.m ≤ z*z := Nat.mul_le_mul (by omega) (by omega)
  unfold exponent N
  change D.b+(lifted D*lifted D+1) ≤ z at hb
  constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
theorem bound (P : Polynomial ℕ) :
    ∃ R : Polynomial ℕ, ∀ D, P.eval (front D) + (scans D + tests D) + overhead D ≤ R.eval (bits D) := by
  have hx : BoundedByPoly bits bits := .base fun _ => le_rfl
  have hb : BoundedByPoly bits Dim.b := .base fun D => by unfold bits Meter.input;omega
  have hm : BoundedByPoly bits Dim.m := .base fun D => by unfold bits Meter.input;omega
  have hq : BoundedByPoly bits Dim.q := .base fun D => by have := D.active;unfold bits Meter.input;omega
  have hf : BoundedByPoly bits front := .add (.add front_poly (.mul hb hm)) (.const _ 2)
  have ho : BoundedByPoly bits overhead := by
    unfold overhead initTiny scale Sampler.capTest Sampler.register Sampler.slots Sampler.draws
      distanceBudget arithmeticFee scratch heavy move
    dsimp only
    with_reducible
      repeat' first | exact hx | exact front_poly | exact hm | exact hq |
        apply BoundedByPoly.const | apply BoundedByPoly.add | apply BoundedByPoly.mul |
        apply BoundedByPoly.pow
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := extra_poly
  obtain ⟨u,hu⟩ := ho
  refine ⟨P.comp p + r + u,fun D => ?_⟩
  rw [eval_add,eval_add,eval_comp]
  exact Nat.add_le_add (Nat.add_le_add (monotone_eval P (hp D)) (hr D)) (hu D)
end LightEFTSpanners.NativeWeighted.Layers.Exact
