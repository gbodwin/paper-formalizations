import LightEFTSpanners.CorrectedRationalWidths

/-! Widths for every relaxation, also for intermediate values that
lose a minimum comparison. The graph may be any sampled subgraph.
Neither shortest-path simplicity nor a denominator oracle is needed. -/
namespace LightEFTSpanners.Raw
open RationalDistance CorrectedRuntime
variable {n b : ℕ}

def distanceWidth (b i : ℕ) := 1+i*(b+1)
def entryFits (b : ℕ) (a : Option ℚ) : Prop := ∀ x, a = some x → Fits b x

theorem entryFits.widen {a : Option ℚ} (h : entryFits b a) {c : ℕ} (hle : b ≤ c) :
    entryFits c a := fun x hx => (h x hx).widen hle

theorem best_fits {a d : Option ℚ} (ha : entryFits b a) (hd : entryFits b d) :
    entryFits b (best a d) := by
  cases a with
  | none => exact hd
  | some x =>
    cases d with
    | none => exact ha
    | some y =>
      change entryFits b (some (min x y))
      rcases le_total x y with h | h
      · rw [min_eq_left h]
        exact ha
      · rw [min_eq_right h]
        exact hd

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Key n → ℚ)
    (hw : ∀ e, Fits b (w e))
include hw

theorem candidate_fits (d : Vector (Option ℚ) n) (i : ℕ)
    (hd : ∀ v : Fin n, entryFits (distanceWidth b i) d[v.val]) (u v : Fin n) :
    entryFits (distanceWidth b (i+1)) (candidate G w d u v) := by
  intro x hx
  unfold candidate at hx
  split at hx
  · obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    apply ((hw _).add (hd v y hy)).widen
    unfold distanceWidth
    rw [Nat.succ_mul]
    omega
  · contradiction

theorem scan_fits (d : Vector (Option ℚ) n) (i : ℕ)
    (hd : ∀ v : Fin n, entryFits (distanceWidth b i) d[v.val])
    (u : Fin n) (l : List (Fin n)) :
    entryFits (distanceWidth b (i+1)) (scanWork G w d u l).1 := by
  induction l with
  | nil =>
    apply (hd u).widen
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
  | cons v vs ih =>
    rw [scanWork_cons]
    exact best_fits (candidate_fits G w hw d i hd u v) ih

theorem table_fits (v : Fin n) (i : ℕ) (u : Fin n) :
    entryFits (distanceWidth b i) (tableWork G w v i).1[u.val] := by
  induction i generalizing u with
  | zero =>
    simp only [tableWork_zero,table_zero,Vector.getElem_ofFn,Fin.eta]
    intro x hx
    split at hx
    · cases hx
      simpa [distanceWidth] using Fits.zero
    · contradiction
  | succ i ih =>
    rw [tableWork_succ]
    simpa only [stepWork,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta] using
      scan_fits G w hw (tableWork G w v i).1 i ih u (List.finRange n)

omit hw in
theorem test_widths {xs : List (Row n)} {k : ℕ} {eps : ℚ} (hv : Valid xs) (he : Encoded xs b)
    (hk : k < 2^b) (heps : Fits b eps) (u v : Fin n) :
    let w := weight xs
    Fits (3*b+6) (introStretch eps k*w s(u,v)) ∧
    (∀ i ≤ n, ∀ a : Fin n, entryFits (distanceWidth b n) (tableWork G w v i).1[a.val]) ∧
    ∀ i < n, ∀ a d : Fin n, ∀ l : List (Fin n),
      entryFits (distanceWidth b n) (candidate G w (tableWork G w v i).1 a d) ∧
      entryFits (distanceWidth b n) (scanWork G w (tableWork G w v i).1 a l).1 := by
  have hw := encoded_weight hv he
  have h := table_fits G _ hw v
  refine ⟨Fits.limit heps hk he.1 (hw _),fun i hi a => (h i a).widen ?_,?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  · intro i hi a d l
    have hi' : distanceWidth b (i+1) ≤ distanceWidth b n :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    exact ⟨(candidate_fits G _ hw _ i (h i) a d).widen hi',
      (scan_fits G _ hw _ i (h i) a l).widen hi'⟩

end LightEFTSpanners.Raw
