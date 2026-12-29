import PathDiscrepancy.Lattice

/-! Section 6 at unbounded sizes. Separate the external incidence and
no-tie input on the original lattice from the planar witness. The binary
scale is justified directly by 2^(g-1) ≤ N for the constructed size N. -/
namespace PathDiscrepancy.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem walk_stats (f : ℕ → ℕ) (i j d : ℕ) :
    (gridWalk f i j d).toFinset.card = d+1 ∧
    (∀ v ∈ gridWalk f i j d, i ≤ v.1) ∧
    ∀ v ∈ gridWalk f i j d, ∀ w ∈ gridWalk f i j d, v.1 = w.1 → v = w := by
  induction d generalizing i j with
  | zero => simp [gridWalk]
  | succ d ih =>
    obtain ⟨card,lb,inj⟩ := ih (i+1) (j+f i)
    have fresh : (i,j) ∉ (gridWalk f (i+1) (j+f i) d).toFinset := by
      intro h
      exact Nat.not_succ_le_self _ (lb _ (List.mem_toFinset.mp h))
    rw [gridWalk]
    refine ⟨by rw [List.toFinset_cons,card_insert_of_notMem fresh,card],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|m
      · exact le_rfl
      exact (Nat.le_succ _).trans (lb v m)
    intro v hv w hw eq
    rcases List.mem_cons.mp hv with rfl|h <;> rcases List.mem_cons.mp hw with rfl|k
    · rfl
    · have := lb _ k
      dsimp at eq
      omega
    · have := lb _ h
      dsimp at eq
      omega
    · exact inj _ h _ k eq

omit [IsStrictOrderedRing R] in
theorem step_inside {ψ : ℕ → R} {S : Finset Node} {E : Finset Edge}
    {b : R} {p : List Node} {s t : Node} (hs : s ∈ S)
    (h : Ordered.route (step S E ψ b) s t p) : p.toFinset ⊆ S := by
  induction p using List.twoStepInduction generalizing s with
  | nil => simp
  | singleton v =>
    have e : v = s := Option.some.inj h.1
    simpa [e] using hs
  | cons_cons x y p _ ih =>
    have e : x = s := Option.some.inj h.1
    subst s
    have m := (List.isChain_cons_cons.mp h.2.2).1.2.1
    rw [List.toFinset_cons,insert_subset_iff]
    exact ⟨hs,ih y m (Drawing.tail_route h)⟩

def walks (L : ℕ) (j : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :=
  gridWalk (f i) 0 (j i) (L-1)

def rows (L : ℕ) (j : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :=
  (walks L j f i).toFinset

/-- All data concern the original rectangular grid. No planar graph,
shortest path or discrepancy conclusion is assumed. -/
structure Input (R : Type*) [Field R] [LinearOrder R] (U A n : ℕ) where
  L : ℕ
  m : ℕ
  D : ℕ
  B : ℕ
  M : ℕ
  k : ℕ
  F : ℕ
  g : ℕ
  j : ℕ → ℕ
  f : ℕ → ℕ → ℕ
  ψ : ℕ → R
  P : Finset ℕ
  big : n ≤ L*m
  len : 0 < L
  bd : B ≤ D
  budget : L*B ≤ m/2
  shift : ∀ i, i+1 < L → ψ i ≤ ψ (i+1)
  starts : ∀ i ∈ P, j i < m/2
  choose : ∀ i ∈ P, ∃ b ≤ (B:R), picks ψ b L D (f i)
  diag : ∀ u ∈ nodes L m, gram P (bitMatrix (rows L j f)) u u ≤ M
  pair : ∀ i ∈ P, ∀ u ∈ rows L j f i, ∀ v ∈ rows L j f i,
    gap u.1 v.1 * gram P (bitMatrix (rows L j f)) u v ≤ L
  size : L ≤ 2^k
  many : L*m * (k+1) ≤ P.card
  degree : L*m * M ≤ A * (P.card * L)
  scale : L*m ≤ (F*L)^2
  pos : 0 < P.card
  gp : 1 ≤ g
  log : 2^(g-1) ≤ L*m
  rise : D ≤ U*g^2
  layers : F ≤ U*g

variable {n U A : ℕ}

theorem Input.routes (h : Input R U A n) : ∀ i ∈ h.P, ∃ b s t,
    Ordered.route (step (nodes h.L h.m) (lattice h.L h.m h.D) h.ψ b)
      s t (walks h.L h.j h.f i) := by
  intro i hi
  obtain ⟨b,hb,p⟩ := h.choose i hi
  obtain ⟨t,ht⟩ := first_half p h.bd hb h.shift h.len h.budget _ (h.starts i hi)
  exact ⟨b,_,t,ht⟩

theorem Input.layered (h : Input R U A n) :
    LayeredInput h.P (nodes h.L h.m) (rows h.L h.j h.f) Prod.fst h.L h.M := by
  refine ⟨?_,?_,fun _ hv => (mem_nodes.mp hv).1,?_,h.diag,h.pair⟩
  · intro i hi
    obtain ⟨b,hb,p⟩ := h.choose i hi
    have s := h.starts i hi
    obtain ⟨t,ht⟩ := first_half p h.bd hb h.shift h.len h.budget _ s
    exact step_inside (mem_nodes.mpr ⟨h.len,by dsimp; omega⟩) ht
  · intro i _
    exact (walk_stats (h.f i) 0 (h.j i) (h.L-1)).1.trans (Nat.sub_add_cancel h.len)
  intro i _ v hv w hw
  exact (walk_stats (h.f i) 0 (h.j i) (h.L-1)).2.2 v (List.mem_toFinset.mp hv)
    w (List.mem_toFinset.mp hw)

theorem unbounded_planar (ext : LarsenTrace.{0,0})
    (source : ∀ n, Nonempty (Input R U A n)) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (E : Finset Edge) (ψ : ℕ → R)
      (W : R) (P : Finset ℕ) (Q : ℕ → List (Site C)) (g : ℕ),
      n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧ Plane E ψ K ∧
      (∀ x y, compressed E ψ K x y → 0 < tariff W x y) ∧
      (∀ x y : Site C, tariff W x y = tariff W y x) ∧
      (∀ i ∈ P, ∃ x y, Ordered.uniqueSimple (compressed E ψ K) (tariff W) x y (Q i) ∧
        (Q i).toFinset ⊆ K ∧ (Q i).IsChain (fun u v => level u < level v)) ∧
      lowerWitness P K (fun i => (Q i).toFinset) K.card (3*(U+1)^3*U^2*(24*(A+2))^4*g^8) := by
  obtain ⟨h⟩ := source n
  have valid : ∀ e ∈ lattice h.L h.m h.D, e.1 ∈ nodes h.L h.m ∧ e.2 ≤ h.D :=
    fun _ he => (edge_iff.mp he).1
  obtain ⟨C,K,W,Q,lo,_,plane,pos,sym,selected,hard⟩ :=
    planar_rate ext valid h.routes h.layered h.k A h.F h.size
      (by rw [count_nodes]; exact h.many) (by rw [count_nodes]; exact h.degree)
      (by rw [count_nodes]; exact h.scale) h.pos h.len U h.g h.gp h.rise h.layers
  rw [count_nodes] at lo
  exact ⟨C,K,lattice h.L h.m h.D,h.ψ,W,h.P,Q,h.g,h.big.trans lo,h.gp,h.log.trans lo,plane,pos,sym,selected,hard⟩

end PathDiscrepancy.Grid
