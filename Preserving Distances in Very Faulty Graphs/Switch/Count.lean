import Switch.Middle
namespace VeryFaulty.Unit.Switch
open Finset
open scoped Classical
variable {V I J R : Type} [Fintype V] [Fintype R] {k b L g l M : ℕ}
    {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
    {G : Edges V} {O : R → Edges V}

/-- The demand pattern must have a multiple cover by induced matchings.
The exception and multiplicity terms depend on the graph size and gap. -/
theorem packing (h : Code (pruning G O) X Y x y L g)
    (hk : 0 < k) (small : Fintype.card V < b^k) (fit : 2*k*l < g) :
    ∃ (E : Finset R) (A : V → Finset R), E.card ≤ Fintype.card V*(2*k*b) ∧
      (∀ v, Induced x y (A v)) ∧
      ∀ r ∉ E, l ≤ (univ.filter fun v => r ∈ A v).card := by
  obtain ⟨D⟩ := routes h
  let E := univ.filter (Large D k)
  let A := fun v => univ.filter fun r => ∃ d, Middle D r v d
  refine ⟨E,A,?_,?_,?_⟩
  · rw [← card_univ (α := V)]
    apply exceptional D.φ E _ hk (by simpa using small)
    intro r hr
    obtain ⟨u,v,p⟩ := (mem_filter.mp hr).2
    exact ⟨u,mem_univ _,v,mem_univ _,p⟩
  · intro v r hr s hs
    obtain ⟨d,p⟩ := (mem_filter.mp hr).2
    obtain ⟨e,c⟩ := (mem_filter.mp hs).2
    exact switch D p c
  intro r hr
  obtain ⟨f,hf⟩ := levels D (r := r) (k := k) (by simpa [E] using hr) fit
  have sub : univ.image f ⊆ univ.filter fun v => r ∈ A v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hf i⟩⟩
  simpa only [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
    using card_le_card sub

theorem capacity (h : Code (pruning G O) X Y x y L g)
    (hk : 0 < k) (small : Fintype.card V < b^k) (fit : 2*k*l < g)
    (cap : ∀ A : Finset R, Induced x y A → A.card ≤ M) :
    Fintype.card R*l ≤ Fintype.card V*(2*k*b)*l + Fintype.card V*M := by
  obtain ⟨E,A,ce,ind,many⟩ := packing h hk small fit
  have ub : (univ \ E).card*l ≤ Fintype.card V*M := by
    calc
      _ = ∑ _r ∈ univ \ E, l := by simp
      _ ≤ ∑ r ∈ univ \ E, (univ.filter fun v => r ∈ A v).card :=
        sum_le_sum fun r hr => many _ (mem_sdiff.mp hr).2
      _ = ∑ v, ((univ \ E).filter fun r => r ∈ A v).card := by
        simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _v : V, M := sum_le_sum fun v _ =>
        (card_le_card (show ((univ \ E).filter fun r => r ∈ A v) ⊆ A v from
          fun _ e => (mem_filter.mp e).2)).trans (cap _ (ind v))
      _ = _ := by simp
  have le := Nat.mul_le_mul_right l ce
  rw [← card_univ (α := R),← card_sdiff_add_card_eq_card (subset_univ E),add_mul]
  omega

theorem full (h : Code (pruning G O) X Y x y L g)
    (hk : 0 < k) (small : Fintype.card V < b^k) (fit : 2*k < g)
    (allPairs : ∀ i j, ∃ r, x r = i ∧ y r = j) :
    Fintype.card R ≤ Fintype.card V*(2*k*b) + Fintype.card V := by
  have cap (A : Finset R) (p : Induced x y A) : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨t,a,c⟩ := allPairs (x r) (y s)
    exact p r hr s hs t a c
  simpa using capacity h hk small (l := 1) (by simpa using fit) cap

set_option exponentiation.threshold 50000
/-- For the B.8 scaling from the previous checkpoint, even the
single power test p/h forces a large induced matching. -/
theorem test1902 {d : ℕ} (hd : 2^60 ≤ d) (n : Fintype.card V ≤ d^1902)
    (h : Code (pruning G O) X Y x y L d)
    (many : d^2216 ≤ Fintype.card R) :
    ∃ A : Finset R, Induced x y A ∧ d^314 < A.card := by
  have pos : 1 < d := by omega
  by_contra! bad
  have small : Fintype.card V < (d^272)^7 := by
    rw [← pow_mul]
    exact n.trans_lt (Nat.pow_lt_pow_right pos (by decide))
  have le := capacity h (by decide) small (l := d/16) (by omega) bad
  have lb : d ≤ 32*(d/16) := by omega
  have bd := Nat.mul_le_mul many lb
  have main : d^2217 ≤ 32*(d^1902*(2*7*d^272)*d + d^1902*d^314) := by
    calc
      _ = d^2216*d := by ring
      _ ≤ _ := bd
      _ = 32*(Fintype.card R*(d/16)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ le
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ n) (Nat.div_le_self _ _))
        (Nat.mul_le_mul_right _ n))
  have less : 32*(d^1902*(2*7*d^272)*d + d^1902*d^314) < d^2217 := by
    calc
      _ = 448*d^2175 + 32*d^2216 := by ring
      _ ≤ 448*d^2216 + 32*d^2216 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))) _
      _ = 480*d^2216 := by ring
      _ < d*d^2216 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  exact less.not_ge main
end VeryFaulty.Unit.Switch
