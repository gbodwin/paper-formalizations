import OptimalInner.Density

/-! Definitions 1.1 and 1.4. An explicit shortest walk realizes a finite
distance. Disconnected pairs have no such witness. These wrappers accept
hypotheses restricted to the vertex set and to shortest original walks. -/
namespace OptimalInner
open Obstacle Pipe
variable {V E : Type}

def Dist (G : Graph V) (x y : V) (d : ℕ) :=
  Travel G.adj x y d ∧ ∀ n, Travel G.adj x y n → d ≤ n

theorem shortest {G : Graph V} {x y : V} {n : ℕ} (w : Travel G.adj x y n) :
    ∃ d ≤ n, Dist G x y d := by
  classical
  have h : ∃ m, Travel G.adj x y m := ⟨n,w⟩
  exact ⟨Nat.find h,Nat.find_min' h w,Nat.find_spec h,fun _ h' => Nat.find_min' h h'⟩

theorem inside_or_nil {G : Graph V} {x y : V} {n : ℕ} (w : Travel G.adj x y n) :
    (x ∈ G.nodes ∧ y ∈ G.nodes) ∨ (x = y ∧ n = 0) := by
  obtain ⟨π,rfl,rfl,r⟩ := w
  cases n with
  | zero => exact Or.inr ⟨rfl,rfl⟩
  | succ n => exact Or.inl ⟨(G.endpoints _ _ (r 0 (by omega))).1,
      (G.endpoints _ _ (r n (by omega))).2⟩

def Additive (G H : Graph V) (δ : ℝ) :=
  H.nodes = G.nodes ∧ (∀ u v, H.adj u v → G.adj u v) ∧
    ∀ x ∈ G.nodes, ∀ y ∈ G.nodes, ∀ n, Dist G x y n →
      ∃ l, Dist H x y l ∧ (l:ℝ) ≤ n+δ

theorem theorem_1_3_finite (C : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ (m ν : ℕ) (G : Graph (Point (Base m ν))),
      M < G.nodes.card ∧
      ∀ H : Graph (Point (Base m ν)), (H.edges.card:ℝ) ≤ C*G.nodes.card →
        ∀ δ : ℝ, Additive G H δ → 0 < δ ∧ (G.nodes.card:ℝ)^3 < K*δ^17 := by
  obtain ⟨K,pk,family⟩ := theorem_1_3 C hc
  refine ⟨K,pk,?_⟩
  intro M
  obtain ⟨m,ν,G,big,hard⟩ := family M
  refine ⟨m,ν,G,big,?_⟩
  rintro H few δ ⟨-,sub,approx⟩
  apply hard H.edges few δ
  intro x y n w
  rcases inside_or_nil w with ⟨hx,hy⟩|⟨rfl,rfl⟩
  · obtain ⟨d,le,dst⟩ := shortest w
    obtain ⟨l,dist,cost⟩ := approx x hx y hy d dst
    refine ⟨l,Travel.map (R := H.adj) id (fun u v uv => ⟨sub u v uv,H.pair.mpr uv⟩) dist.1,?_⟩
    exact cost.trans (add_le_add_left (by exact_mod_cast le) _)
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
    obtain ⟨l,-,le⟩ := approx v hv v hv 0 ⟨Travel.stay _ _,fun _ _ => Nat.zero_le _⟩
    exact ⟨0,Travel.stay _ _,by rw [Nat.cast_zero]; simpa using (Nat.cast_nonneg l).trans le⟩

variable [DecidableEq E]

def Emulator (G : Graph V) (H : Weighted V E) (δ : ℝ) :=
  (∀ e, H.left e ∈ G.nodes ∧ H.right e ∈ G.nodes) ∧
  ∀ x ∈ G.nodes, ∀ y ∈ G.nodes,
    (∀ w s, H.Route x y w s → ∃ n, Dist G x y n ∧ (n:ℝ) ≤ w) ∧
    ∀ n, Dist G x y n → ∃ w s, H.Route x y w s ∧ w ≤ (n:ℝ)+δ

theorem endpoints_route {G : Graph V} {H : Weighted V E}
    (inside : ∀ e, H.left e ∈ G.nodes ∧ H.right e ∈ G.nodes)
    {x y : V} {w : ℝ} {s : Finset E} (run : H.Route x y w s) :
    (x ∈ G.nodes ∧ y ∈ G.nodes) ∨ (x = y ∧ w = 0) := by
  induction run with
  | nil _ => exact Or.inr ⟨rfl,rfl⟩
  | forward e _ ih =>
    refine Or.inl ⟨(inside e).1,?_⟩
    rcases ih with h|⟨rfl,-⟩
    · exact h.2
    · exact (inside e).2
  | backward e _ ih =>
    refine Or.inl ⟨(inside e).2,?_⟩
    rcases ih with h|⟨rfl,-⟩
    · exact h.2
    · exact (inside e).1

theorem theorem_1_5_finite (C : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ G : Graph (Point Clique.End),
      M < G.nodes.card ∧
      ∀ (F : Type) [DecidableEq F] [Fintype F] (H : Weighted (Point Clique.End) F),
        (Fintype.card F : ℝ) ≤ C*G.nodes.card →
        ∀ δ : ℝ, Emulator G H δ → 0 < δ ∧ (G.nodes.card:ℝ) < K*δ^14 := by
  obtain ⟨K,pk,family⟩ := theorem_1_5 C hc
  refine ⟨K,pk,?_⟩
  intro M
  obtain ⟨G,big,hard⟩ := family M
  refine ⟨G,big,?_⟩
  rintro F _ _ H few δ ⟨inside,metric⟩
  have lower : H.Noncontracting G.adj := by
    intro x y w s run
    rcases endpoints_route inside run with ⟨hx,hy⟩|⟨rfl,rfl⟩
    · obtain ⟨n,dst,le⟩ := (metric x hx y hy).1 w s run
      exact ⟨n,le,dst.1⟩
    · exact ⟨0,by simp,Travel.stay _ _⟩
  apply hard F H few lower δ
  intro x y n walk
  rcases inside_or_nil walk with ⟨hx,hy⟩|⟨rfl,rfl⟩
  · obtain ⟨d,le,dst⟩ := shortest walk
    obtain ⟨w,s,run,cost⟩ := (metric x hx y hy).2 d dst
    exact ⟨w,s,run,cost.trans (add_le_add_left (by exact_mod_cast le) _)⟩
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
    obtain ⟨w,s,run,cost⟩ := (metric v hv v hv).2 0 ⟨Travel.stay _ _,fun _ _ => Nat.zero_le _⟩
    obtain ⟨n,le,-⟩ := lower v v w s run
    exact ⟨0,∅,.nil _,(Nat.cast_nonneg n).trans (le.trans cost)⟩

end OptimalInner
