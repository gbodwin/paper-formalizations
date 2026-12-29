import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Pages 34–37. The finite index arithmetic does not use promises about
the geometry of a band or the lengths in an attached tree. -/
namespace OptimalInner.Band

variable {ν : ℕ}

abbrev Index (ν : ℕ) := Fin (ν * ν)

def key (row col : Fin ν) : Index ν := finProdFinEquiv (row, col)

theorem key_val (i j : Fin ν) : (key i j).val = j.val + ν*i.val := rfl

theorem key_inj {i j k l : Fin ν} (h : key i j = key k l) : i = k ∧ j = l :=
  Prod.mk.inj (finProdFinEquiv.injective h)

theorem key_surj (k : Index ν) : ∃ i j : Fin ν, key i j = k := by
  obtain ⟨⟨i,j⟩,h⟩ := finProdFinEquiv.surjective k
  exact ⟨i,j,h⟩

theorem key_interval (i j : Fin ν) :
    i.val * ν + 1 ≤ (key i j).val + 1 ∧ (key i j).val + 1 ≤ (i.val+1) * ν := by
  rw [key_val, Nat.add_mul, Nat.one_mul, Nat.mul_comm ν]
  omega

theorem key_residue (i j : Fin ν) :
    (key i j).val % ν = j.val := by
  rw [key_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

variable {V : Type} [DecidableEq V]

def rowSet (s : Index ν → V) (i : Fin ν) : Finset V :=
  Finset.univ.image (fun j => s (key i j))

def colSet (t : Index ν → V) (j : Fin ν) : Finset V :=
  Finset.univ.image (fun i => t (key i j))

theorem row_iff {s : Index ν → V} (hs : Function.Injective s)
    (i : Fin ν) (k : Index ν) :
    s k ∈ rowSet s i ↔ i.val * ν + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ (i.val + 1)*ν := by
  constructor
  · intro h
    obtain ⟨j, -, he⟩ := Finset.mem_image.mp h
    rw [← hs he]
    exact key_interval i j
  · intro h
    obtain ⟨i',j,rfl⟩ := key_surj k
    have h' := key_interval i' j
    have e : i' = i := by
      apply Fin.ext
      rcases lt_trichotomy i'.val i.val with hlt | he | hgt
      · have : (i'.val + 1)*ν ≤ i.val*ν := Nat.mul_le_mul_right ν hlt
        omega
      · exact he
      · have : (i.val + 1)*ν ≤ i'.val*ν := Nat.mul_le_mul_right ν hgt
        omega
    subst i'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem col_iff {t : Index ν → V} (ht : Function.Injective t)
    (j : Fin ν) (k : Index ν) :
    t k ∈ colSet t j ↔ k.val % ν = j.val := by
  constructor
  · intro h
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp h
    rw [← ht he]
    exact key_residue i j
  · intro h
    obtain ⟨i,j',rfl⟩ := key_surj k
    rw [key_residue] at h
    have e := Fin.ext h
    subst j'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem factor_sizes {s t : Index ν → V} (hs : Function.Injective s)
    (ht : Function.Injective t) (i j : Fin ν) :
    (rowSet s i).card = ν ∧ (colSet t j).card = ν := by
  constructor
  · unfold rowSet
    rw [Finset.card_image_of_injective _ (fun _ _ h => (key_inj (hs h)).2)]
    simp
  · unfold colSet
    rw [Finset.card_image_of_injective _ (fun _ _ h => (key_inj (ht h)).1)]
    simp

theorem partitions {s t : Index ν → V} (hs : Function.Injective s)
    (ht : Function.Injective t) (k : Index ν) :
    (∃! i, s k ∈ rowSet s i) ∧ (∃! j, t k ∈ colSet t j) := by
  obtain ⟨i,j,rfl⟩ := key_surj k
  constructor
  · refine ⟨i, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    intro l hl
    obtain ⟨m, -, h⟩ := Finset.mem_image.mp hl
    exact (key_inj (hs h)).1
  · refine ⟨j, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    intro l hl
    obtain ⟨m, -, h⟩ := Finset.mem_image.mp hl
    exact (key_inj (ht h)).2

theorem matched {s t : Index ν → V} (hs : Function.Injective s)
    (ht : Function.Injective t) (i j : Fin ν) :
    ∃! k : Index ν, s k ∈ rowSet s i ∧ t k ∈ colSet t j := by
  refine ⟨key i j, ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, ?_⟩
  rintro k ⟨h₁,h₂⟩
  obtain ⟨l, -, e⟩ := Finset.mem_image.mp h₁
  obtain ⟨m, -, f⟩ := Finset.mem_image.mp h₂
  have h := (key_inj ((hs e).trans (ht f).symm)).2
  subst l
  exact (hs e).symm

/-- Separate copies of the two root types, one per band and factor. -/
abbrev Root (b ν : ℕ) := Fin b × Fin ν
def critical (b ν : ℕ) : Finset (Root b ν × Root b ν) :=
  Finset.univ.image (fun p : Fin b × Fin ν × Fin ν => ((p.1, p.2.1), (p.1, p.2.2)))

theorem critical_iff {b : ℕ} (s t : Root b ν) : (s,t) ∈ critical b ν ↔ s.1 = t.1 := by
  constructor
  · intro h
    obtain ⟨⟨i,j,k⟩,-,e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rcases s with ⟨i,j⟩
    rcases t with ⟨l,k⟩
    change i = l → _
    rintro rfl
    exact Finset.mem_image.mpr ⟨(i,j,k), Finset.mem_univ _, rfl⟩

theorem counts (b ν : ℕ) :
    Fintype.card (Root b ν) = b*ν ∧ (critical b ν).card = b*ν^2 := by
  constructor
  · simp [Root]
  · unfold critical
    have hi : Function.Injective (fun p : Fin b × Fin ν × Fin ν =>
        ((p.1, p.2.1), (p.1, p.2.2))) := by
      rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2.2)
    rw [Finset.card_image_of_injective _ hi]
    simp [sq]

end OptimalInner.Band
