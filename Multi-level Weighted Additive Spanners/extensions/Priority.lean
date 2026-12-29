import Rates
import Binary
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V} {S : ℕ → Finset V} {L : ℕ} {R : ℕ → Edges V}
  {β : V → V → ℝ} {ρ : Sym2 V → ℕ} {x y : V}

def Rated (G : Graph V) (P : V → ℕ) (β : V → V → ℝ) (ρ : Sym2 V → ℕ) :=
  ∀ x y, 0 < min (P x) (P y) →
    Covers G (G.E.filter fun e => min (P x) (P y) ≤ ρ e) (β x y) x y

theorem down {U : Finset E} {r : E → ℕ} : Antitone (slice U r) := by
  intro i j h e he
  obtain ⟨m,a⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨m,h.trans_lt a⟩

theorem to_rates (h : Antitone S) (p : ∀ x y, 0 ≤ β x y)
    (ok : Feasible (system G S h β p) L R) :
    Rated G (rank L S) β (rank L R) := by
  intro x y pos
  let a := min (rank L S x) (rank L S y)
  have hx := (rank_iff (A := S) (fun _ _ ij _ => h ij) (i := a-1) (x := x)).mp
    ((Nat.sub_lt pos one_pos).trans_le (min_le_left ..))
  have hy := (rank_iff (A := S) (fun _ _ ij _ => h ij) (i := a-1) (x := y)).mp
    ((Nat.sub_lt pos one_pos).trans_le (min_le_right ..))
  intro t w
  obtain ⟨j,q,b⟩ := (ok.1 _ hx.1).2 _ hx.2 _ hy.2 _ w
  refine ⟨j,q.mono ?_,b⟩
  intro e he
  have b : a-1 < rank L R e := (rank_iff ok.2).mpr ⟨hx.1,he⟩
  change 0 < a at pos
  exact mem_filter.mpr ⟨(ok.1 _ hx.1).1 he,show a ≤ rank L R e by omega⟩

theorem from_rates (h : Antitone S) (p : ∀ x y, 0 ≤ β x y)
    (ok : Rated G (rank L S) β ρ) :
    Feasible (system G S h β p) L (slice G.E ρ) := by
  refine ⟨fun i hi => ⟨filter_subset ..,?_⟩,fun _ _ h _ => down h⟩
  intro x hx y hy t w
  have big : i < min (rank L S x) (rank L S y) :=
    lt_min ((rank_iff (fun _ _ ij _ => h ij)).mpr ⟨hi,hx⟩)
      ((rank_iff (fun _ _ ij _ => h ij)).mpr ⟨hi,hy⟩)
  obtain ⟨j,q,b⟩ := ok x y ((Nat.zero_le _).trans_lt big) t w
  refine ⟨j,q.mono ?_,b⟩
  intro e he
  obtain ⟨m,g⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨m,big.trans_le g⟩

theorem attainable (h : Antitone S) (p : ∀ x y, 0 ≤ β x y) (v : ℕ) :
    (∃ R, Feasible (system G S h β p) L R ∧ cost L R = v) ↔
    (∃ ρ, (∀ e ∈ G.E, ρ e ≤ L) ∧ Rated G (rank L S) β ρ ∧ (∑ e ∈ G.E, ρ e) = v) := by
  constructor
  · rintro ⟨R,ok,rfl⟩
    exact ⟨_,fun _ _ => rank_le,to_rates h p ok,
      (cost_rates G.E (fun i hi => (ok.1 i hi).1)).symm⟩
  · rintro ⟨ρ,b,ok,rfl⟩
    exact ⟨_,from_rates h p ok,slice_cost b⟩

def raised (L : ℕ) (S : ℕ → Finset V) := slice (S 0) (up ∘ rank L S)

theorem raised_rank (h : Antitone S) (L : ℕ) :
    rank (up L) (raised L S) = up ∘ rank L S := by
  funext x
  by_cases m : x ∈ S 0
  · exact rank_slice (ρ := up ∘ rank L S) (fun _ _ => up_mono rank_le) m
  have no : ∀ i, x ∉ S i := fun i mem => m (h (Nat.zero_le i) mem)
  have z : rank L S x = 0 := by simp [rank,no]
  have u : ∀ i, x ∉ raised L S i := fun i mem => m (mem_filter.mp mem).1
  rw [Function.comp_apply,z,show up 0 = 0 by rfl]
  simp [rank,u]

theorem job_level (h : Antitone S) {k : ℕ} (hk : k < depth L) :
    raised L S (2^k-1) = S (first k) := by
  have pos : 0 < 2^k := by positivity
  ext x
  simp only [raised,slice,mem_filter,Function.comp_apply,
    show ∀ b : ℕ, 2^k-1 < b ↔ 2^k ≤ b from fun b => by omega,up_threshold,
    rank_iff (A:=S) (fun _ _ ij _ => h ij)]
  exact ⟨fun m => m.2.2,fun m => ⟨h (Nat.zero_le _) m,inside_round hk,m⟩⟩

theorem raise_rates {P : V → ℕ} (ok : Rated G P β ρ) :
    Rated G (up ∘ P) β (up ∘ ρ) := by
  intro x y high t w
  simp only [Function.comp_apply,← up_mono.map_min] at high ⊢
  have pos : 0 < min (P x) (P y) := by
    have := up_bounds (min (P x) (P y))
    omega
  obtain ⟨j,q,b⟩ := ok x y pos t w
  refine ⟨j,q.mono ?_,b⟩
  intro e he
  obtain ⟨m,g⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨m,up_mono g⟩

/-- Even the levels above L up to the next power are charged. -/
theorem twice (h : Antitone S) (p : ∀ x y, 0 ≤ β x y)
    (ok : Feasible (system G S h β p) L R) :
    let Q := slice G.E (up ∘ rank L R)
    Feasible (system G (raised L S) down β p) (up L) Q ∧
    cost (up L) Q ≤ 2 * cost L R := by
  constructor
  · apply from_rates
    rw [raised_rank h]
    exact raise_rates (to_rates h p ok)
  · rw [slice_cost (ρ:=up ∘ rank L R) (fun _ _ => up_mono rank_le),
      cost_rates G.E (fun i hi => (ok.1 i hi).1),mul_sum]
    exact sum_le_sum fun _ _ => (up_bounds _).2

end
end MLWAS.Continuous.Original
