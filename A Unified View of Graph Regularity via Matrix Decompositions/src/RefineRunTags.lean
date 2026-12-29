import RefineRunStage

open Finset
namespace GraphRegularity.RefineRun
open GraphRegularity.Uniform
variable {V J : Type} {n l : ℕ} [DecidableEq J]

def old (f : V → J) (p : V × V) : Measured Bool :=
  binary (fun a b => decide (a = b)) (load f p.1) (load f p.2)

def both (C : Cut V) (p : V × V) : Measured Bool :=
  binary Bool.and (old C.1 p) (old C.2 p)

def weakMatch (f : V → J) (C : Cut V) (p : V × V) : Measured Bool :=
  binary Bool.and (old f p) (both C p)

def misses [Fintype J] (C : J × J → Cut V) (p : V × V) : Measured ℕ :=
  ∑ b, let D := load C b
       let v := both D.1 p
       (if v.1 then (0:ℕ) else 1,D.2+v.2+1+1)

def strongMatch [Fintype J] (f : V → J) (C : J × J → Cut V) (p : V × V) : Measured Bool :=
  binary Bool.and (old f p) (unary (fun a => decide (a = 0)) (misses C p))

theorem old_eq (f : V → J) (p : V × V) : (old f p).1 = true ↔ f p.1 = f p.2 := by
  change decide (f p.1 = f p.2) = true ↔ _
  simp

omit [DecidableEq J] in
theorem misses_eq [Fintype J] (C : J × J → Cut V) (p : V × V) :
    (misses C p).1 = 0 ↔ ∀ b, (C b).1 p.1 = (C b).1 p.2 ∧ (C b).2 p.1 = (C b).2 p.2 := by
  simp [misses,both,old_eq,binary,load,Prod.fst_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem strongMatch_cost [Fintype J] (f : V → J) (C : J × J → Cut V) (p : V × V) :
    (strongMatch f C p).2 = 3+(Fintype.card J*Fintype.card J*10+1)+1 := by
  simp [strongMatch,old,unary,binary,load,misses,both,Prod.snd_sum]

variable [Fintype V]
def weakNext (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (α : ℚ) (f : V → J) : Measured ((V × V → Bool) × ℚ) :=
  let W := weak e q U A α f
  let B := tab (pairs e) (weakMatch f W.1.1)
  ((B.1,W.1.2),W.2+B.2)

def strongNext [Fintype J] (e : V ≃ Fin n) (u : J ≃ Fin l) (q : Table V → Cut V) (U : ℕ)
    (A : Table V) (α : ℚ) (f : V → J) : Measured ((V × V → Bool) × ℚ) :=
  let W := strong e u q U A α f
  let B := tab (pairs e) (strongMatch f W.1.1)
  ((B.1,W.1.2),W.2+B.2)

def wc (m U : ℕ) := weakCost m U + m*m*(11+3)
def sc (m k U : ℕ) := strongCost m k U + m*m*(3+(k*k*10+1)+1+3)

theorem weakNext_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (α : ℚ) (f : V → J) : (weakNext e q U A α f).2 = wc (Fintype.card V) U := by
  unfold weakNext
  dsimp only
  rw [weak_cost,tab_cost _ _ (c:=11) (fun _ => rfl),Fintype.card_prod]
  rfl

theorem strongNext_cost [Fintype J] (e : V ≃ Fin n) (u : J ≃ Fin l) (q : Table V → Cut V)
    (U : ℕ) (A : Table V) (α : ℚ) (f : V → J) :
    (strongNext e u q U A α f).2 = sc (Fintype.card V) (Fintype.card J) U := by
  unfold strongNext
  dsimp only
  rw [strong_cost,tab_cost _ _ (strongMatch_cost _ _),Fintype.card_prod]
  rfl

theorem wc_bound (m U : ℕ) : wc m U ≤ 4 * Cost.Block.ops m 1 + U := by
  unfold wc weakCost base Cost.Block.ops
  ring_nf
  omega

theorem sc_bound (m k U : ℕ) : sc m k U ≤ 4 * Cost.Block.ops m k + k*k*U := by
  unfold sc strongCost base Cost.Block.ops
  ring_nf
  omega

variable [Nonempty V] {A : Table V} {G : Graph V} {α : ℚ} {q : Table V → Cut V} {Q : Mat V → Cut V}
theorem weakNext_eq (hg : lift A = G.adj) (hp : 0 < α) (impl : ∀ D, q D = Q (lift D))
    (e : V ≃ Fin n) (U : ℕ) (P : State V) [DecidableEq P.J] :
    let W := weakNext e q U A α P.f
    (∀ p, W.1.1 p = true ↔ (Uniform.grow G α Q P).f p.1 = (Uniform.grow G α Q P).f p.2) ∧
    (W.1.2:ℝ) = singleAmount G α Q P := by
  have h := weak_eq hg hp impl e U P
  refine ⟨fun p => ?_,h.2⟩
  unfold weakNext
  dsimp only
  rw [tab_eq,h.1]
  change _ ↔ (Set.rangeFactorization (singleTag G α Q P) p.1 =
    Set.rangeFactorization (singleTag G α Q P) p.2)
  rw [Subtype.ext_iff]
  change _ ↔ singleTag G α Q P p.1 = singleTag G α Q P p.2
  simp [weakMatch,old_eq,both,binary,singleTag,Prod.ext_iff]

theorem strongNext_eq (hg : lift A = G.adj) (hp : 0 < α) (impl : ∀ D, q D = Q (lift D))
    (e : V ≃ Fin n) (U : ℕ) (P : State V) [DecidableEq P.J] (u : P.J ≃ Fin l) :
    let W := strongNext e u q U A α P.f
    (∀ p, W.1.1 p = true ↔ (advance G α Q P).f p.1 = (advance G α Q P).f p.2) ∧
    (W.1.2:ℝ) = amount G α Q P := by
  have h := strong_eq hg hp impl e U P u
  refine ⟨fun p => ?_,h.2⟩
  unfold strongNext
  dsimp only
  rw [tab_eq,h.1]
  change _ ↔ (Set.rangeFactorization (tag G α Q P) p.1 =
    Set.rangeFactorization (tag G α Q P) p.2)
  rw [Subtype.ext_iff]
  change _ ↔ tag G α Q P p.1 = tag G α Q P p.2
  simp [strongMatch,old_eq,binary,unary,misses_eq,tag,Prod.ext_iff,funext_iff]

end GraphRegularity.RefineRun
