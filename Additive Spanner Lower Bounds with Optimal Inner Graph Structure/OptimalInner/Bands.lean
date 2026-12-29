import OptimalInner.CoreWalk
import OptimalInner.Factors

/-! Finite realization of the repaired bands, including the critical pair
matching and an injection into unordered core edges. -/
namespace OptimalInner.Core

open OptimalInner.Band
abbrev Idx (m : ℕ) := Fin (4*m) × Fin m × Fin m
abbrev Box (m f : ℕ) := Fin (100*m*f) × Fin (1600*m^2*f)
abbrev PairId (m ν : ℕ) := Idx m × Fin ν × Fin ν
abbrev EdgeId (m ν f : ℕ) := PairId m ν × Fin f

variable {m ν f : ℕ}

def direction (a : Idx m) : ℤ := 12*(m : ℤ) + a.1.val
def base (a : Idx m) : Pt := (a.2.1.val, a.2.2.val)
def node (a : Idx m) (j : ℕ) (k : Index ν) : Pt := point (direction a) (base a) k.val j

theorem dir_ok (a : Idx m) : Dir m (direction a) := by
  unfold direction Dir
  have := a.1.isLt
  omega

theorem base_ok (a : Idx m) : Seed m (base a) := by
  unfold Seed base
  dsimp
  omega

theorem node_inside (a : Idx m) (k : Index ν) (j : ℕ)
    (size : ν*ν = m*f) (hj : j ≤ f) : Grid m f (node a j k) := by
  have h : k.val < m*f := lt_of_lt_of_eq k.isLt size
  have hf : 0 < f := by
    by_contra! fail
    have hf : f = 0 := by omega
    simp [hf] at h
  have hm : 0 < m := Nat.zero_lt_of_lt a.2.1.isLt
  exact inside (by omega) (by omega) (dir_ok a) (base_ok a) (by omega)
    (by rw [← Nat.cast_mul]; omega) (by omega) (by omega)

theorem node_inj (a : Idx m) (j : ℕ) : Function.Injective (node (ν := ν) a j) := by
  intro k l h
  have hx := congrArg Prod.fst h
  simp only [node, point] at hx
  exact Fin.ext (by omega)

theorem finite_sizes (m ν f : ℕ) :
    Fintype.card (Box m f) = 160000*m^3*f^2 ∧
    Fintype.card (Idx m) = 4*m^3 ∧
    Fintype.card (Idx m × Fin ν) = 4*m^3*ν ∧
    Fintype.card (PairId m ν) = 4*m^3*ν^2 ∧
    Fintype.card (EdgeId m ν f) = 4*m^3*ν^2*f := by
  simp only [Box, Idx, PairId, EdgeId, Fintype.card_prod, Fintype.card_fin]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Each matching pair has a straight route inside the box. -/
theorem matched_route (a : Idx m) (i j : Fin ν) (size : ν*ν = m*f) :
    node a 0 (key i j) ∈ rowSet (node a 0) i ∧
    node a f (key i j) ∈ colSet (node a f) j ∧
    Walk m (fun t => node a t (key i j)) f ∧
    ∀ t ≤ f, Grid m f (node a t (key i j)) := by
  exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
    core_walk (dir_ok a) (base a) _ _, fun t ht => node_inside a _ t size ht⟩

/-- The endpoints may be ANY leaves of the prescribed two factors. -/
theorem factor_shortest (a : Idx m) (i j : Fin ν) {π : ℕ → Pt} {n : ℕ}
    (start : π 0 ∈ rowSet (node a 0) i) (stop : π n ∈ colSet (node a f) j)
    (walk : Walk m π n) (len : n ≤ f) :
    n = f ∧ ∀ t ≤ n, π t = node a t (key i j) := by
  obtain ⟨l,-,hl⟩ := Finset.mem_image.mp start
  obtain ⟨r,-,hr⟩ := Finset.mem_image.mp stop
  have hm : 0 < m := Nat.zero_lt_of_lt a.2.1.isLt
  have hs : π 0 = point (direction a) (base a) (key i l).val 0 := by
    simpa only [node, Nat.cast_zero] using hl.symm
  obtain ⟨hn,hk,h⟩ := shortest_grid (by omega : 0 < (m : ℤ)) (dir_ok a)
    hs (l := (key r j).val) hr.symm walk len
  have e : key i l = key r j := Fin.ext (by omega)
  have e' := (key_inj e).2
  subst l
  exact ⟨hn,h⟩

def vertex (p : PairId m ν) (t : ℕ) : Pt := node p.1 t (key p.2.1 p.2.2)
def edge (e : EdgeId m ν f) : Finset Pt := {vertex e.1 e.2.val, vertex e.1 (e.2.val+1)}

theorem edge_inj : Function.Injective (edge (m := m) (ν := ν) (f := f)) := by
  rintro ⟨⟨a,i,j⟩,t⟩ ⟨⟨b,k,l⟩,u⟩ eq
  have hm : 0 < m := Nat.zero_lt_of_lt a.2.1.isLt
  have h := congrArg (fun s : Finset Pt => (s : Set Pt)) eq
  simp only [edge, Finset.coe_insert, Finset.coe_singleton, vertex, node,
    Nat.cast_add, Nat.cast_one] at h
  have h' := Set.pair_eq_pair_iff.mp h
  obtain ⟨hw,hb,hk,ht⟩ := private_step (by omega : 0 < (m : ℤ))
    (dir_ok a) (dir_ok b) (base_ok a) (base_ok b)
    (k := (key i j).val) (l := (key k l).val) (i := t.val) (j := u.val) h'
  have ab : a = b := by
    unfold direction at hw
    have x := congrArg Prod.fst hb
    have y := congrArg Prod.snd hb
    simp only [base] at x y
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have tu : t = u := Fin.ext (by omega)
  have kl : key i j = key k l := Fin.ext (by omega)
  obtain ⟨rfl,rfl⟩ := key_inj kl
  rw [ab, tu]

theorem private_count (m ν f : ℕ) :
    (Finset.univ.image (edge (m := m) (ν := ν) (f := f))).card = 4*m^3*ν^2*f := by
  rw [Finset.card_image_of_injective _ edge_inj, Finset.card_univ]
  exact (finite_sizes m ν f).2.2.2.2

end OptimalInner.Core
