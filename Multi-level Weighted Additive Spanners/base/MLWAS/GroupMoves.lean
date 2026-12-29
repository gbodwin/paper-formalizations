import MLWAS.CutPaths
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}

abbrev Move (V : Type) := Sum V (OptionId V × Finset V)
variable {p : Move V}

def moves (G : Graph V) : Finset (Move V) :=
  (univ.image Sum.inl) ∪ (((options G.E G) ×ˢ univ).image Sum.inr)

def edges (G : Graph V) : Move V → Edges V
  | .inl z => tree G z
  | .inr (o,A) => bundle G A o

def wins : Move V → Trip G → Prop
  | .inl z, D => hit z D
  | .inr (o,A), D => D.x ∈ A ∧ D.y ∈ A ∧ joins o D

def base : Move V → ℕ
  | .inl _ => Fintype.card V
  | .inr (_,A) => 4*A.card

def step : Move V → ℕ
  | .inl _ => 1
  | .inr (o,_) => scale o.2

def value (p : Move V) (D : Trip G) : ℝ := if wins p D then 1/(step p:ℝ) else 0

def gain (T : Finset (Trip G)) (p : Move V) := ∑ D ∈ T, value p D

def score (T : Finset (Trip G)) (p : Move V) := gain T p / base p

def Best (T : Finset (Trip G)) (p : Move V) :=
  p ∈ moves G ∧ ∀ q ∈ moves G, score T q ≤ score T p

omit [Fintype V] in
theorem step_pos (p : Move V) : 0 < step p := by
  rcases p with z|⟨⟨e,j⟩,A⟩
  · exact Nat.one_pos
  exact pow_pos (by decide) _

theorem value_pos (p : Move V) (D : Trip G) : 0 ≤ value p D := by
  unfold value; split <;> positivity

theorem score_pos (T : Finset (Trip G)) (p : Move V) : 0 ≤ score T p :=
  div_nonneg (sum_nonneg fun D _ => value_pos p D) (Nat.cast_nonneg _)

theorem hits_pos (w : wins p D) : 0 < base p := by
  rcases p with z|⟨o,A⟩
  · exact Fintype.card_pos_iff.mpr ⟨z⟩
  exact Nat.mul_pos (by decide) (card_pos.mpr ⟨_,w.1⟩)

theorem gain_eq (T : Finset (Trip G)) (p : Move V) :
    gain T p = ((T.filter (wins p)).card:ℝ) / step p := by
  unfold gain value
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

theorem credit (h : Best T p) (q : Move V) (m : q ∈ moves G) :
    gain T q ≤ score T p * base q := by
  by_cases z : base q = 0
  · have : gain T q = 0 := by
      apply sum_eq_zero
      intro D _
      unfold value; exact ite_eq_right (fun w => (hits_pos w).ne' z)
    simp [this,z]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mp (h.2 q m)

theorem cost_bound (G : Graph V) (p : Move V) :
    edges G p ⊆ G.E ∧ (edges G p).card ≤ base p * step p := by
  rcases p with z|⟨o,A⟩
  · exact ⟨tree_sub G z,by simpa [base,step,edges] using tree_size G z⟩
  refine ⟨attach_sub,(bundle_card G A o).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (card_filter_le ..))

theorem included (w : wins p D) : Within G (edges G p) D.x D.y (limit D) := by
  rcases p with z|⟨o,A⟩
  · exact w
  simp only [wins,joins,serves] at w
  obtain ⟨hx,hy,t,b,r⟩ := w
  refine ⟨_,b,r.mono ?_⟩
  have sub : ({D.x,D.y} : Finset V) ⊆ A := by
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have sub' : active G {D.x,D.y} ⊆ active G A := by
    intro x h
    obtain ⟨a,y,c,u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub a,y,sub c,u,v⟩
  intro e he
  obtain ⟨⟨z,x⟩,m,g⟩ := mem_biUnion.mp he
  obtain ⟨a,b⟩ := mem_product.mp m
  exact mem_biUnion.mpr ⟨(z,x),mem_product.mpr ⟨a,sub' b⟩,g⟩

end
end MLWAS.Continuous.Cut

