import VeryFaulty.Transfer

namespace VeryFaulty.Unit
open Finset
variable {V I J R : Type} [DecidableEq V]

/-- A family of graphs indexed by bits. Each index has a designated
pair whose distance is short when its bit is set and far otherwise. -/
structure Code (K : (R → Bool) → Edges V) (X : I → V) (Y : J → V)
    (x : R → I) (y : R → J) (L g : ℕ) : Prop where
  clean : ∀ b, Clean (K b)
  sep : ∀ b, Separated (K b) X Y L
  yes : ∀ b r, b r = true → Walk (K b) one (X (x r)) (Y (y r)) L
  no : ∀ b r, b r = false → Far (K b) (X (x r)) (Y (y r)) (L+g)

/-- Sufficient finite B.8 variant. Retaining bit r preserves a witness
even with every other assigned set deleted. -/
noncomputable def pruning (K : Edges V) (owned : R → Edges V) (b : R → Bool) : Edges V := by
  classical
  exact K.filter fun e => ∀ r, e ∈ owned r → b r = true

theorem owned_code [DecidableEq R] (K : Edges V) (X : I → V) (Y : J → V) (x : R → I) (y : R → J)
    (L g : ℕ) (owned : R → Edges V) (clean : Clean K) (sep : Separated K X Y L)
    (yes : ∀ r, Walk (pruning K owned (fun i => decide (i = r))) one (X (x r)) (Y (y r)) L)
    (no : ∀ r, Far (K \ owned r) (X (x r)) (Y (y r)) (L+g)) :
    Code (pruning K owned) X Y x y L g := by
  classical
  have sub (b) : pruning K owned b ⊆ K := filter_subset _ _
  refine ⟨fun b _ _ h he => clean (sub b h) (sub b he),
    fun b i j d p => sep i j d (p.mono (sub b)),?_,?_⟩
  · intro b r hr
    apply (yes r).mono
    intro e he
    obtain ⟨h,hb⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨h,?_⟩
    intro i hi
    have eq : i = r := of_decide_eq_true (hb i hi)
    exact eq.symm ▸ hr
  · intro b r hr d p
    apply no r d
    apply p.mono
    intro e he
    obtain ⟨h,hb⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨h,fun hi => by have := hb r hi; simp [hr] at this⟩

/-- Threshold formulation allowing two-sided additive error β. -/
def Approx {State : Type} (enc : Edges V → State)
    (dec : State → Edges V → Set ℕ) (G : Edges V) (s t : V) (f β : ℕ) : Prop :=
  ∀ ⦃F⦄, F ⊆ G → F.card ≤ f → ∀ a,
    (Within (G \ F) one s t a → a+β ∈ dec (enc G) F) ∧
    (a ∈ dec (enc G) F → Within (G \ F) one s t (a+β))

variable [Fintype V] [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
  {K : (R → Bool) → Edges V} {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
  {L g β : ℕ}

omit [Fintype V] [Fintype R] [DecidableEq R] in
theorem readBit {State : Type} (A : Frame V I J) (h : Code K A.X A.Y x y L g)
    (hs : Adapt A.S 1 g) (ht : Adapt A.T 2 g) (hg : 2*β < g)
    (enc : Edges A.N → State) (dec : State → Edges A.N → Set ℕ)
    (ok : ∀ b, Approx enc dec (A.graph (K b)) A.s A.t 3 β)
    (r : R) : ∃ F a, ∀ b, a ∈ dec (enc (A.graph (K b))) F ↔ b r = true := by
  obtain ⟨F,a,p⟩ := prepare hs (A.u (x r))
  obtain ⟨D,c,q⟩ := prepare ht (A.v (y r))
  refine ⟨A.query F D,a+1+L+1+c+β,?_⟩
  intro b
  obtain ⟨hf,hc⟩ := A.legal (K := K b) p q
  constructor
  · intro ans
    by_contra! hn
    obtain ⟨d,u,hd⟩ := (ok b hf hc _).2 ans
    obtain ⟨φ,hφ,h0,h1⟩ := A.shield p q (h.sep b) (h.no b r (by simpa using hn))
    have := potential hφ u
    omega
  · intro hy
    exact (ok b hf hc _).1 ⟨_,A.short p q (h.yes b r hy),le_rfl⟩

/-- Theorem 3.6 transfer, with fixed queries and all parameters explicit. -/
theorem theorem36_transfer (h : Code K X Y x y L g) (hg : 2*β < g)
    (d e : ℕ) (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e^2) :
    ∃ A : Frame V I J, Fintype.card A.N ≤ Fintype.card V + overhead d 1 g + overhead e 2 g ∧
    A.s ≠ A.t ∧ (∀ b, Clean (A.graph (K b))) ∧
    ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
    ∀ (enc : Edges A.N → State) (dec : State → Edges A.N → Set ℕ),
      (∀ b, Approx enc dec (A.graph (K b)) A.s A.t 3 β) → Fintype.card R ≤ bits := by
  obtain ⟨A,rfl,rfl,hs,ht,hc⟩ := scaffold X Y 1 2 d e g hd he (by simpa) hj
  refine ⟨A,hc,(by intro h; cases h),fun b => A.clean hs.1 ht.1 (h.clean b),?_⟩
  intro State inst bits hbits enc dec ok
  have inj : Function.Injective (fun b => enc (A.graph (K b))) := by
    intro b c he
    funext r
    obtain ⟨F,a,hr⟩ := readBit A h hs ht hg enc dec ok r
    change enc (A.graph (K b)) = enc (A.graph (K c)) at he
    exact Bool.eq_iff_iff.mpr (by rw [← hr b,← hr c,he])
  have count : 2^Fintype.card R ≤ Fintype.card State := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  by_contra! hn
  exact hbits.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans count)
end VeryFaulty.Unit
