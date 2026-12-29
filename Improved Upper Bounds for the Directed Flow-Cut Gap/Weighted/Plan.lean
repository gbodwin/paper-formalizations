import Source.Final
namespace Directed.Weighted
open Finset Fair.Code
structure Plan (X : Type) where
  order : ℕ
  run : List Bool → X × ℕ

variable {X Y : Type} {C n N : ℕ}

def Plan.bits (p : Plan X) (C : ℕ) :=
  if p.order = 0 then 0 else Difference.lengthBound p.order C

def Plan.pure (x : X) : Plan X := ⟨0,fun _ => (x,0)⟩
def Plan.map (p : Plan X) (f : X → Y) : Plan Y :=
  ⟨p.order,fun t => ((f (p.run t).1),(p.run t).2)⟩

open scoped Classical in
structure Good (C n N : ℕ) (p : Plan X) (valid cheap : X → Prop) : Prop where
  room : p.order ≤ N
  size : p.bits C ≤ Serial.tapeBound p.order C
  fee : ∀ t, t.length = p.bits C → (p.run t).2 ≤ Ram.ceiling p.order C
  ok : ∀ t, valid (p.run t).1
  risk : fair (p.bits C) (fun t => if cheap (p.run t).1 then 0 else 1) ≤ 1/(n:ℝ)^C

theorem Good.pure {x : X} {v q : X → Prop} (h : v x) (e : q x) :
    Good C n N (Plan.pure x) v q := by
  refine ⟨Nat.zero_le _,by simp [Plan.bits,Plan.pure],fun _ _ => Nat.zero_le _,fun _ => h,?_⟩
  simp only [Plan.pure,e,ite_true,Fair.Code.const]
  positivity

theorem Good.map {v q : X → Prop} {s b : Y → Prop} {f : X → Y} {p : Plan X}
    (h : Good C n N p v q) (u : ∀ x, v x → s (f x)) (g : ∀ x, v x → q x → b (f x)) :
    Good C n N (p.map f) s b := by
  refine ⟨h.room,h.size,h.fee,fun t => u _ (h.ok t),?_⟩
  apply le_trans _ h.risk
  apply Fair.Code.monotone
  intro t _
  by_cases e : q (p.run t).1
  · simp [Plan.map,e,g _ (h.ok t) e]
  simp only [ite_eq_right e]
  split <;> norm_num

theorem Good.weaken {v q b : X → Prop} {p : Plan X} (h : Good C n N p v q)
    (g : ∀ x, q x → b x) : Good C n N p v b :=
  h.map (f:=id) (fun _ t => t) (fun x _ t => g x t)

def Cap (N A : ℕ) : Prop := 2 ≤ A ∧ ∀ i ≤ N, Source.factor i ≤ (A:ℝ)

variable {V K : Type} [Fintype V] [LinearOrder V]
 [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
 (G : V → V → Prop) [DecidableRel G]

def uniform (k : K) (C : ℕ) : Plan (Finset V) :=
  if 3 ≤ Fintype.card V then ⟨Fintype.card V,Ram.result G ⌈1/k⌉₊ C⟩ else .pure univ

omit [LinearOrder V] [Fintype V] [DecidableRel G] [FloorSemiring K] in
theorem uniform_cut {k : K} (hk : 0 < k) {Y : Finset V} {d : ℕ}
    (hd : ∀ j : ℕ, (1/k ≤ (j:K)) → d ≤ j)
    (a : Program.Transversal G (d:ℝ) Y) : Cuts G (fun _ => k) Y := by
  classical
  apply cuts_simple.mpr
  intro x y hf
  apply a x y
  intro l hl
  apply Nat.cast_le.mpr
  apply hd
  apply (div_le_iff₀ hk).mpr
  have e := (far_simple (w := fun _ => k) (fun _ => hk.le)).mp hf l hl
  simpa only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hl.2.1] using e
end Directed.Weighted
