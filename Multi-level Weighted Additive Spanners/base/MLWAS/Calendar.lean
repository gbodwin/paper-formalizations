import MLWAS.Windows
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def lengths (G : Graph V) : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => insert 0 (G.E.biUnion fun e => (lengths G n).image fun t => G.w e + t)

theorem unit_exists (G : Graph V) : ∃ a : ℝ, 0 < a ∧ ∀ e ∈ G.E, a ≤ G.w e := by
  rcases G.E.eq_empty_or_nonempty with eq|ne
  · exact ⟨1,one_pos,by simp [eq]⟩
  obtain ⟨e,h,m⟩ := exists_min_image G.E G.w ne
  exact ⟨_,(G.bounds _ h).1,m⟩

theorem mem_lengths {r : ℝ} (hp : 0 < r) (small : ∀ e ∈ G.E, r ≤ G.w e)
    (p : Walk G G.E x y d) (n : ℕ) (l : d ≤ n*r) : d ∈ lengths G n := by
  induction p generalizing n with
  | nil => cases n <;> simp [lengths]
  | @cons x y z u e p ih =>
    have a := small _ e
    have b := nonneg Subset.rfl p
    cases n with
    | zero => simp at l; linarith
    | succ n =>
      rw [Nat.cast_succ,add_mul,one_mul] at l
      rw [lengths]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,e,mem_image.mpr
        ⟨u,ih n (by linarith),rfl⟩⟩)

def unit (G : Graph V) := (unit_exists G).choose

def dates (G : Graph V) (x y : V) :=
  let bound := dist0 G x y + 2*G.W
  (lengths G ⌈bound / unit G⌉₊).filter fun t => Walk G G.E x y t ∧ t ≤ bound

theorem dates_iff : d ∈ dates G x y ↔ Walk G G.E x y d ∧ d ≤ dist0 G x y + 2*G.W := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have e : 0 < unit G ∧ ∀ a ∈ G.E, unit G ≤ G.w a := (unit_exists G).choose_spec
  exact mem_lengths e.1 e.2 h.1 _ (h.2.trans ((div_le_iff₀ e.1).mp (Nat.le_ceil _)))

variable [Fintype V]

def width (G : Graph V) := (univ : Finset (V × V)).sup (fun e => (dates G e.1 e.2).card) + 1

omit [Fintype V] in
theorem upper {A : Type} [Fintype A] (f : A → ℕ) (x : A) : f x < univ.sup f + 1 := by
  apply Nat.lt_succ_of_le; exact le_sup (mem_univ x)

theorem date_count (G : Graph V) (x y : V) : (dates G x y).card < width G :=
  upper (fun e : V × V => (dates G e.1 e.2).card) (x,y)

def slot (G : Graph V) (x y : V) (r : Fin (width G)) : ℝ :=
  if h : r.val < Fintype.card ↥(dates G x y) then
    ((Fintype.equivFin ↥(dates G x y)).symm ⟨r.val,h⟩).val
  else 0

theorem slot_spec (m : d ∈ dates G x y) : ∃ r, slot G x y r = d := by
  let z : ↥(dates G x y) := ⟨d,m⟩
  let e := Fintype.equivFin ↥(dates G x y)
  have a := (e z).isLt
  have b : (e z).val < width G := by
    have c : Fintype.card ↥(dates G x y) < width G := by simpa using date_count G x y
    exact a.trans c
  refine ⟨⟨_,b⟩,?_⟩
  rw [slot,dite_eq_left a]
  exact congrArg Subtype.val (e.symm_apply_apply z)

end
end MLWAS.Continuous

