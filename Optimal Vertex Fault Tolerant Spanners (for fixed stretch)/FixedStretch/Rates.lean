import FixedStretch.Conventions

namespace FixedStretch
open SimpleGraph VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- A deterministic encoding may depend on the vertex labels, the size, and
the fixed parameters. Complexity of evaluating its answers is unrestricted.
Every query is legal in the specific encoded input. -/
def Fits (mode : Mode) (s f : ℕ) (bits : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    ∃ (enc : SimpleGraph V → List Bool) (read : Decoder V),
    (∀ H, (enc H).length ≤ bits (Fintype.card V)) ∧
    ∀ H a b D, Legal H mode f D →
      dist H unitW D a b ≤ read (enc H) a b D ∧
      read (enc H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b

/-- A root-free formulation of little-o, using all positive reciprocal
integer tolerances after raising the ratio to the power k*d.
The fixed f is outside the eventual quantifier. -/
def PowerLittleO (d k f : ℕ) (bits : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C*bits n^(k*d) < f^(k-1)*n^((k+1)*d)

theorem space_bound {mode : Mode} {s f : ℕ} {bits : ℕ → ℕ}
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (fit : Fits mode s f bits) (h : InputBound G mode s f) :
    G.edgeFinset.card ≤ bits (Fintype.card V) := by
  obtain ⟨enc,read,hlen,ok⟩ := fit V
  obtain ⟨H,_,hH⟩ := h enc read (fun H _ => ok H)
  exact hH.trans (hlen H)

/-- Theorem 4 with a lower-bound constant independent of f. -/
theorem vertex_rate (k : ℕ) (hk : 2 ≤ k) (girth : GirthFamily k) :
    ∃ C : ℕ, 0 < C ∧ ∀ f : ℕ, 1 ≤ f → ∀ bits : ℕ → ℕ,
      Fits .vertex (2*k-1) f bits → ∀ N, ∃ n ≥ N, Large 1 k f C n (bits n) := by
  obtain ⟨C,hC,h⟩ := theorems2_4 k (by omega) girth
  refine ⟨C,hC,?_⟩
  intro f hf bits fit N
  obtain ⟨n,hn,G,hm,_,hb,_⟩ := h f hf N
  have hh := space_bound fit (vertex_input hb)
  refine ⟨Fintype.card (Fin n × Fin (copies .vertex k f)),by simpa using hn,?_⟩
  exact hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))

theorem theorem4 (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (girth : GirthFamily k) :
    ¬ ∃ bits, Fits .vertex (2*k-1) f bits ∧ PowerLittleO 1 k f bits := by
  rintro ⟨bits,fit,h⟩
  obtain ⟨C,hC,lb⟩ := vertex_rate k hk girth
  obtain ⟨N,hN⟩ := h C hC
  obtain ⟨n,hn,hm⟩ := lb f hf bits fit N
  exact (not_lt_of_ge hm) (hN n hn)

/-- Theorem 5 under the printed order of fixed parameters, on unweighted
graphs, with query failures restricted to the input graph. This does not
give the stronger uniform-in-f lower-bound constant. -/
theorem theorem5 (k f : ℕ) (hk : 2 ≤ k) (hf : 1 ≤ f) (girth : GirthFamily k) :
    ¬ ∃ bits, Fits .edge (2*k-1) f bits ∧ PowerLittleO (scale .edge k) k f bits := by
  rintro ⟨bits,fit,h⟩
  obtain ⟨C,hC,lb⟩ := theorem5_fixed k f (by omega) hf girth
  obtain ⟨N,hN⟩ := h C hC
  obtain ⟨n,hn,G,hm,hb⟩ := lb N
  have hh := space_bound fit hb
  rw [Fintype.card_fin] at hh
  exact (not_lt_of_ge (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)))) (hN n hn)

end FixedStretch
