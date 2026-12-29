import UniqueShortestPaths.Graphs

/-! Definitions 3.2–3.4 and the necessity implication of Theorem 3.5. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] {P : I → Path V} {E : Set (Arc V)} {w : Vector V}

def Supported (f : Vector V) (G : Set (Arc V)) := ∀ e, 0 < f e → e ∈ G

omit [Fintype V] in
theorem Decomp.nonneg {s t : V} {r : ℝ} {f : Vector V} (h : Decomp s t r f) : 0 ≤ f := by
  induction h with
  | nil => exact le_rfl
  | @add r b a f p ha _ _ ih =>
    exact fun e => add_nonneg (ih e) (mul_nonneg ha.le (p.nonneg e))

theorem Realizes.piece_cost (h : Realizes P E w) (i : I) {b : ℝ} {p : Path V}
    (hp : Piece (P i).source (P i).target b p) (hu : Supported p.flow (used P)) :
    p.flow = b • (P i).flow ∨ b * ((P i).flow ⬝ᵥ w) < p.flow ⬝ᵥ w := by
  rcases hp with ⟨rfl,hs,ht,hp⟩ | ⟨rfl,a,q,rfl,hne,ht,hq⟩
  · by_cases he : p = P i
    · exact .inl (by simp [he])
    right
    have hh := (h i).2 p ⟨Path.simple_proper hp,fun e he => h.subset (hu e he)⟩ hs ht he
    simpa [Path.cost_flow] using hh
  · right
    rw [zero_mul]
    apply h.cycle_pos (c := .step a q) ⟨⟨hne,Path.simple_proper hq⟩,hu⟩ ht
    cases q <;> simp [Path.nodes]

theorem minimal_of_pieces (i : I)
    (h : ∀ {b : ℝ} {p : Path V}, Piece (P i).source (P i).target b p → Supported p.flow E →
      p.flow = b • (P i).flow ∨ b * ((P i).flow ⬝ᵥ w) < p.flow ⬝ᵥ w) {r : ℝ} {f : Vector V}
    (hd : Decomp (P i).source (P i).target r f) (hu : Supported f E) :
    f = r • (P i).flow ∨ r * ((P i).flow ⬝ᵥ w) < f ⬝ᵥ w := by
  induction hd with
  | nil => left; simp
  | @add r b a f p ha hp hr ih =>
    have hu' : Supported f E := fun e he => hu e
      (add_pos_of_pos_of_nonneg he (mul_nonneg ha.le (p.nonneg e)))
    have hp' : Supported p.flow E := fun e he => hu e
      (add_pos_of_nonneg_of_pos (hr.nonneg e) (mul_pos ha he))
    rcases ih hu' with ef | lf <;> rcases h hp hp' with ep | lp
    · left
      rw [ef, ep, add_smul, mul_smul]
    · right
      rw [ef, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        add_mul, mul_assoc]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left lp ha)
    · right
      rw [ep, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        add_mul, mul_assoc]
      exact add_lt_add_of_lt_of_le lf le_rfl
    · right
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_mul, mul_assoc]
      exact add_lt_add lf (mul_lt_mul_of_pos_left lp ha)

variable [Fintype I]

def multiflow (P : I → Path V) := fun i => (P i).flow

/-- In Definition 3.3 equal boundaries with a known multiflow already enforce
the required commodity demands. Equal total load forces support on used arcs. -/
def Rival (F G : I → Vector V) :=
  (∀ i, 0 ≤ G i) ∧ (∀ i, incidence (G i) = incidence (F i)) ∧ ∑ i, G i = ∑ i, F i

def Rigid (F : I → Vector V) := ∀ G, Rival F G → G = F

theorem Rival.support {G : I → Vector V} (h : Rival (multiflow P) G) (i : I) :
    Supported (G i) (used P) := by
  intro e he
  by_contra hn
  have hz : ∀ j, (P j).flow e ≤ 0 := fun j => le_of_not_gt (fun hj => hn ⟨j,hj⟩)
  have hl : 0 < ∑ j, G j e :=
    sum_pos' (fun j _ => h.1 j e) ⟨i,mem_univ i,he⟩
  have heq := congrFun h.2.2 e
  simp only [Finset.sum_apply, multiflow] at heq
  rw [heq] at hl
  exact hl.not_ge (sum_nonpos fun j _ => hz j)

/-- Theorem 3.5, forward direction. There is no lower bound on k in this direction.
No completeness of the host graph or strict positivity of edge weights is assumed. -/
theorem strong_implies_rigid (h : Strong P) : Rigid (multiflow P) := by
  obtain ⟨E,w,hw⟩ := h
  intro G hG
  have hm (i : I) : G i = multiflow P i ∨ multiflow P i ⬝ᵥ w < G i ⬝ᵥ w := by
    have hf : IsFlow (P i).source (P i).target 1 (G i) :=
      ⟨zero_le_one,hG.1 i,by rw [hG.2.1 i]; simp [multiflow]⟩
    simpa [multiflow] using minimal_of_pieces (P := P) (w := w) i (fun hp hu => hw.piece_cost i hp hu) (decompose hf) (hG.support i)
  funext i
  by_contra hn
  have hlt : (∑ j, multiflow P j ⬝ᵥ w) < ∑ j, G j ⬝ᵥ w := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,(hm i).resolve_left hn⟩
    rcases hm j with he|he
    · rw [he]
    exact he.le
  rw [← sum_dotProduct, ← sum_dotProduct, hG.2.2] at hlt
  exact lt_irrefl _ hlt

end UniqueShortestPaths
