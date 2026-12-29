import DPTimeTotal
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast Algorithmic.Arithmetic GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {r : ℕ}

def qPart (w : V → ℚ) (C : Fin r → Cut V) (S : Finset V) (i : Fin r × Bool) : ℚ :=
  ∑ v ∈ S, if (if i.2 then (C i.1).1 v else (C i.1).2 v) then w v else 0

def qCode (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ) (U S : Finset V) :
    Fin (Fintype.card V+1) × (Fin r × Bool → Fin (d+1)) :=
  (⟨S.card,Nat.lt_succ_of_le S.card_le_univ⟩,fun i =>
    ⟨min d ⌊d * qPart w C S i / qPart w C U i⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩)

def qScore [DecidableEq V] (A : V × V → ℚ) (S : Finset V) (b : Bool) :=
  let x := ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S then A p else 0
  if b then x else -x

theorem floor_transfer (x : ℚ) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff,Nat.floor_lt' (Nat.succ_ne_zero _)]
    exact_mod_cast Nat.lt_succ_floor x
  · rw [← Nat.lt_succ_iff,Nat.floor_lt' (Nat.succ_ne_zero _)]
    exact_mod_cast Nat.lt_succ_floor (x:ℝ)

omit [Fintype V] in
theorem part_transfer {e : V → ℝ} {w : V → ℚ} (hw : ∀ i, (w i:ℝ) = e i)
    (C : Fin r → Cut V) (S : Finset V) (i : Fin r × Bool) :
    (qPart w C S i:ℝ) = part e C S i := by
  simp [qPart,part,g,hw,apply_ite Rat.cast]

theorem code_transfer {e : V → ℝ} {w : V → ℚ} (hw : ∀ i, (w i:ℝ) = e i)
    (C : Fin r → Cut V) (d : ℕ) (U S : Finset V) :
    qCode w C d U S = code (g e C) d U S := by
  refine Prod.ext rfl ?_
  funext i
  apply Fin.ext
  change min d ⌊d * qPart w C S i / qPart w C U i⌋₊ =
    min d ⌊d * part e C S i / part e C U i⌋₊
  rw [← floor_transfer,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,
    part_transfer hw,part_transfer hw]

theorem score_transfer [DecidableEq V] {A : Mat V} {B : V × V → ℚ}
    (ha : ∀ p, (B p:ℝ) = A p) (S : Finset V) (b : Bool) :
    (qScore B S b : ℝ) = signed b (Dynamic.score A S) := by
  have h : ((∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S then B p else 0:ℚ):ℝ) =
      Dynamic.score A S := by
    rw [Rat.cast_sum]
    apply sum_congr rfl
    intro p _
    simp [ha,inside,cutOf,apply_ite Rat.cast]
  cases b <;> simp [signed,qScore,h]

variable [Nonempty V] {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ : ℕ}
theorem rational_codes (ha : RatVec A) (ht : τ ∈ R) (hp : 0 < τ)
    {D : Output V} (hd : initial A τ Q κ = some D) :
    ∃ w : V → ℚ, (∀ i, (w i:ℝ) = D.e i) ∧
      ∀ d U S, qCode w D.mask d U S = code (g D.e D.mask) d U S := by
  have f := fast_record A τ Q κ hp
  rw [hd] at f
  have v : Arithmetic.Valid D := f.1.symm ▸ (rational_output (Q := Q) (κ := κ) ha ht).1
  choose w hw using fun i => RingHom.mem_fieldRange.mp (v.1 i)
  have eq : ∀ i, (w i:ℝ) = D.e i := hw
  exact ⟨w,eq,code_transfer eq D.mask⟩

end GraphRegularity.DPTime
