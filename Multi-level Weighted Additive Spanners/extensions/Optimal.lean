import Priority
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} {G : Graph V} {S : ℕ → Finset V} {L : ℕ} {R : ℕ → Edges V}
  {β : V → V → ℝ} {H : Edges V} {x y : V} {u v c : ℝ}

/-- Record the largest weight along the actual walk. -/
inductive Peak (G : Graph V) : V → V → ℝ → ℝ → Prop
  | nil (x : V) : Peak G x x 0 0
  | cons {x z y : V} {d b : ℝ} : s(x,z) ∈ G.E → Peak G z y d b →
      Peak G x y (G.w s(x,z)+d) (max (G.w s(x,z)) b)

theorem record (w : Walk G G.E x y u) : ∃ v, Peak G x y u v := by
  induction w with
  | nil => exact ⟨_,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.cons e p⟩

theorem peak_bound (p : Peak G x y u v) :
    Walk G G.E x y u ∧ 0 ≤ v ∧ v ≤ G.W := by
  induction p with
  | nil => exact ⟨.nil _,le_rfl,G.pos⟩
  | cons e _ ih =>
    exact ⟨.cons e ih.1,ih.2.1.trans (le_max_right ..),max_le (G.bounds _ e).2 ih.2.2⟩

def Local (G : Graph V) (b : V → V → ℝ) :=
  ∀ x y, (∃ d, Peak G x y d (b x y) ∧ Short G G.E x y d) ∨
    (¬ ∃ d, Walk G G.E x y d) ∧ b x y = 0

theorem local_exists (G : Graph V) : ∃ b, Local G b := by
  have ex : ∀ x y, ∃ v, (∃ d, Peak G x y d v ∧ Short G G.E x y d) ∨
      (¬ ∃ d, Walk G G.E x y d) ∧ v = 0 := by
    intro x y
    by_cases h : ∃ d, Walk G G.E x y d
    · obtain ⟨_,w,m⟩ := shortest Subset.rfl h
      obtain ⟨_,v⟩ := record w
      exact ⟨_,Or.inl ⟨_,v,m⟩⟩
    exact ⟨_,Or.inr ⟨h,rfl⟩⟩
  exact ⟨fun x y => (ex x y).choose,fun x y => (ex x y).choose_spec⟩

theorem local_bound (p : Local G β) (x y : V) : 0 ≤ β x y ∧ β x y ≤ G.W := by
  rcases p x y with ⟨_,q,_⟩|⟨_,e⟩
  · exact (peak_bound q).2
  rw [e]
  exact ⟨le_rfl,G.pos⟩

def Opt (P : Problem E) (L : ℕ) :=
  Nat.find (show ∃ v, ∃ R, Feasible P L R ∧ cost L R = v from
    ⟨_,fun _ => P.edges,⟨fun i _ => ⟨Subset.rfl,P.full i⟩,fun _ _ _ _ => Subset.rfl⟩,rfl⟩)

theorem optimum (P : Problem E) (L : ℕ) :
    ∃ R, Feasible P L R ∧ cost L R = Opt P L := by
  unfold Opt
  exact Nat.find_spec (p:=fun v => ∃ R, Feasible P L R ∧ cost L R = v) _

theorem minimal {P : Problem E} {Q : ℕ → Finset E} (ok : Feasible P L Q) :
    Opt P L ≤ cost L Q := Nat.find_min' _ ⟨Q,ok,rfl⟩

theorem binary_optimum (h : Antitone S) (p : ∀ x y, 0 ≤ β x y) (L : ℕ) :
    (∃ R, Flow.Multi G S β L R ∧ Flow.objective G L R = Opt (system G S h β p) L) ∧
    ∀ R, Flow.Multi G S β L R → Opt (system G S h β p) L ≤ Flow.objective G L R := by
  refine ⟨(Flow.costs_iff h G β p _ _).mpr (optimum ..),fun _ m => ?_⟩
  rw [Flow.objective_eq m]
  exact minimal ((Flow.multi_iff h p).mp m)

theorem rounded_optimum (h : Antitone S) (p : ∀ x y, 0 ≤ β x y) (L : ℕ) :
    Opt (system G (raised L S) down β p) (up L) ≤ 2 * Opt (system G S h β p) L := by
  obtain ⟨R,ok,e⟩ := optimum (system G S h β p) L
  rw [← e]
  exact (minimal (twice h p ok).1).trans (twice h p ok).2

theorem global_le_local (h : Antitone S) (loc : Local G β) (hc : 0 ≤ c) (L : ℕ) :
    Opt (system G S h (fun _ _ => c * G.W) (fun _ _ => mul_nonneg hc G.pos)) L ≤
    Opt (system G S h (fun x y => c * β x y)
      (fun x y => mul_nonneg hc (local_bound loc x y).1)) L := by
  obtain ⟨R,ok,e⟩ := optimum (system G S h (fun x y => c * β x y)
      (fun x y => mul_nonneg hc (local_bound loc x y).1)) L
  rw [← e]
  apply minimal
  refine ⟨fun i hi => ⟨(ok.1 i hi).1,?_⟩,ok.2⟩
  intro x hx y hy d w
  obtain ⟨_,q,b⟩ := (ok.1 i hi).2 _ hx _ hy d w
  exact ⟨_,q,b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (local_bound loc x y).2 hc))⟩

/-- Literal existence of an algorithm with the numerical factor is easy
    by exact finite optimization. No efficiency conclusion is attached. -/
theorem exact_only [Fintype V] (G : Graph V) (h : Antitone S) (L : ℕ) :
    ∃ A, Feasible (network G S h) L A ∧ ∀ R, Feasible (network G S h) L R →
      (cost L A:ℝ)*Real.sqrt (S 0).card ≤ Fintype.card V*(cost L R:ℝ) := by
  obtain ⟨A,o,e⟩ := optimum (network G S h) L
  refine ⟨A,o,fun R ok => ?_⟩
  rw [mul_comm (Fintype.card V:ℝ),e]
  have b : Real.sqrt (S 0).card ≤ Fintype.card V := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    exact_mod_cast (card_le_univ (S 0)).trans (show Fintype.card V ≤ Fintype.card V ^ 2 by
      by_cases z : Fintype.card V = 0
      · simp [z]
      simpa using Nat.pow_le_pow_right (show 0 < Fintype.card V by omega) (show 1 ≤ 2 by decide))
  exact mul_le_mul (Nat.cast_le.mpr (minimal ok)) b (by positivity) (by positivity)

end
end MLWAS.Continuous.Original
