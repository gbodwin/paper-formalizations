import VeryFaulty.Subdivision

namespace VeryFaulty.Unit
open Finset
variable {V I J R : Type} [DecidableEq V] [DecidableEq R] [Fintype R]
  {E : Edges V} {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
  {B : R → Edges V} {L g β d e C : ℕ}

omit [Fintype R] in
/-- The full subset encoding works exactly when all the singleton
messages have a length-L witness. -/
theorem Ownership.iff_code (h : Ownership E X Y x y L g B) :
    Code (pruning E B) X Y x y L g ↔
    ∀ r, Walk (pruning E B (fun i => decide (i = r))) one (X (x r)) (Y (y r)) L :=
  ⟨fun z r => z.yes _ r (by simp),
    fun q => owned_code _ _ _ _ _ _ _ _ h.clean h.sep q h.gap⟩

/-- A spanner needs at least one edge from each disjoint block.
This conclusion does not require independent readout. -/
theorem Ownership.inner (h : Ownership E X Y x y L g B) :
    Inner E X Y L g (Fintype.card R) := by
  refine ⟨h.clean,h.sep,?_⟩
  intro H sub hc
  have strict := (owners_card h H).trans_lt hc
  obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬(univ : Finset R) ⊆ owners B H from
    fun a => strict.not_ge (by simpa using card_le_card a))
  refine ⟨x i,y i,h.path i,?_⟩
  intro a p
  exact h.gap i a (p.mono fun e he => mem_sdiff.mpr
    ⟨sub he,fun m => hi (owners_mem.mpr ⟨e,he,m⟩)⟩)

variable [Fintype V] [Fintype I] [Fintype J]

/-- Consequence of B.8's finite local hypotheses with no extra
noninterference assumption. -/
theorem selection36 (h : Ownership E X Y x y L g B) (hg : 2*β < g)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e^2) :
    ∃ (U : Finset R) (A : Frame V I J), Fintype.card R ≤ (2*L-1)*U.card ∧
      Fintype.card V ≤ Fintype.card A.N ∧
      Fintype.card A.N ≤ Fintype.card V + overhead d 1 g + overhead e 2 g ∧ A.s ≠ A.t ∧
      let G := fun b => A.graph (pruning E (fun i : U => B i.val) b)
      (∀ b, Clean (G b)) ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges A.N → State) (dec : State → Edges A.N → Set ℕ),
          (∀ b, Approx enc dec (G b) A.s A.t 3 β) →
          U.card ≤ bits ∧ Fintype.card R ≤ (2*L-1)*bits := by
  obtain ⟨U,sz,cd⟩ := thin_code h (by omega)
  obtain ⟨A,ha,hst,hc,lower⟩ := theorem36_transfer cd hg d e hd he hi hj
  refine ⟨U,A,sz,by simp [Frame.N]; omega,ha,hst,hc,?_⟩
  intro State inst bits hbits enc dec ok
  have a : U.card ≤ bits := by simpa using lower State bits hbits enc dec ok
  exact ⟨a,sz.trans (Nat.mul_le_mul_left _ a)⟩

/-- Sufficient power inequalities after thinning. -/
theorem selection_rate (h : Ownership E X Y x y L g B) (hg : 2*β < g)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hl : 0 < L)
    (hk : (2*L-1)^p*Fintype.card V^(p+1) ≤ (Fintype.card R)^p)
    (hb : Fintype.card V ≤ β^q)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e^2)
    (hs : (g+3)*d^2 ≤ C*Fintype.card V) (ht : (g+3)*e^3 ≤ C*Fintype.card V) :
    ∃ (U : Finset R) (A : Frame V I J), Fintype.card V ≤ Fintype.card A.N ∧
      Fintype.card A.N ≤ factor C*β^q ∧ A.s ≠ A.t ∧
      let G := fun b => A.graph (pruning E (fun i : U => B i.val) b)
      (∀ b, Clean (G b)) ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges A.N → State) (dec : State → Edges A.N → Set ℕ),
          (∀ b, Approx enc dec (G b) A.s A.t 3 β) →
          (Fintype.card A.N)^(p+1) ≤ (factor C)^(p+1)*bits^p := by
  obtain ⟨U,sz,cd⟩ := thin_code h (by omega)
  have hU : Fintype.card V^(p+1) ≤ (Fintype.card U)^p := by
    rw [Fintype.card_coe]
    have h' := hk.trans (Nat.pow_le_pow_left sz p)
    rw [mul_pow] at h'
    exact (Nat.mul_le_mul_left_iff (Nat.pow_pos (by omega : 0 < 2*L-1))).mp h'
  obtain ⟨A,ha,hst,hc,hp'⟩ := rate36 cd hg p q hp hq hU hb hd he hi hj hs ht
  exact ⟨U,A,by simp [Frame.N]; omega,ha,hst,hc,hp'⟩

omit [Fintype V] [Fintype R] [DecidableEq R] in
/-- Fixed-family upper bound, allowing arbitrary preprocessing and query
time. The decoder has the same public description for every message. -/
theorem index_upper (F : (R → Bool) → Edges V) (s t : V) :
    ∃ (enc : Edges V → R → Bool) (dec : (R → Bool) → Edges V → Set ℕ),
      ∀ b f, Approx enc dec (F b) s t f 0 := by
  classical
  let enc := fun G => if h : ∃ b, F b = G then h.choose else fun _ => false
  let dec := fun b D => distance (F b \ D) one s t
  refine ⟨enc,dec,?_⟩
  intro b f D _ _ a
  have eq : F (enc (F b)) = F b := by
    have ex : ∃ c, F c = F b := ⟨b,rfl⟩
    simp only [enc,dite_eq_left ex]
    exact ex.choose_spec
  simp [dec,eq,distance]

namespace Subdivision
set_option synthInstance.maxSize 512
attribute [local instance] eqN
/-- Even after the selectors are attached, every message in this B.8
family admits an exact oracle with d^5 fixed bits. -/
theorem scope_b8 (hd : 2 ≤ d)
    (A : Frame (Vertices d) (SideS d) (SideT d)) :
    let R := SideS d × SideT d
    let G := fun b => A.graph (pruning (net (SideS d) (SideT d) d (pad d)) owned b)
    Fintype.card R = d^5 ∧ d^5*d ≤ Fintype.card A.N ∧
    ∃ (enc : Edges A.N → R → Bool) (dec : (R → Bool) → Edges A.N → Set ℕ),
      ∀ b f, Approx enc dec (G b) A.s A.t f 0 := by
  obtain ⟨_,_,_,count,_,_,_,_,small⟩ := dimensions hd
  refine ⟨count,small.trans ?_,index_upper _ _ _⟩
  simp [Frame.N]; omega
end Subdivision
end VeryFaulty.Unit
