import PartialEFT.Transport
namespace PartialEFT.Suzuki.Wilson
open scoped Pointwise
open Classical
variable {K G : Type} [Field K] [Group G] [MulAction G (Space K)]
variable {i : ℕ} {g : G}

theorem Tracks.zero (a : Tracks K g 0 i) : g • (0 : Space K) = 0 := by
  have h := (a 0 0).mpr (by simp [low])
  have pos : ∀ j : Index, 0 < wt 0 j := by decide
  funext k
  by_contra e
  exact (pos k).not_ge (h k e)

def origin (K : Type) [Field K] (b : Bool) := axes K (if b then 1 else 2)

theorem root_space (z : Space K) : z ∈ origin K false ↔ low 0 1 z := by
  change (∀ j : Index, 2 ≤ j.val → z j = 0) ↔ _
  simp only [low,base_band]
  constructor
  · intro h j e
    exact Nat.lt_of_not_ge fun b => e (h j b)
  · intro h j e
    by_contra z
    exact (h j z).not_ge e

theorem root_fixed (a : Tracks K g 0 0) : g • origin K false = origin K false := by
  ext z
  rw [Set.mem_smul_set,root_space]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (a _ _).mpr ((root_space x).mp hx)
  · intro hz
    exact ⟨g⁻¹ • z,(root_space _).mpr ((a.inv _ _).mpr hz),smul_inv_smul _ _⟩

def hits (i d : ℕ) (x : Set (Space K)) := ∃ z ∈ x, z ≠ 0 ∧ low i d z

def inside (i : ℕ) (x : Set (Space K)) := ∀ z ∈ x, low i 1 z

noncomputable def height (i : ℕ) (b : Bool) (x : Set (Space K)) :=
  if b then (if hits i 1 x then 1 else if hits i 3 x then 3 else if hits i 5 x then 5 else 7)
  else if inside i x then 0 else if hits i 1 x then 2 else if hits i 3 x then 4 else
    if hits i 5 x then 6 else 8

theorem height_move (a : Tracks K g 0 i) (b : Bool) (x : Set (Space K)) :
    height 0 b (g • x) = height i b x := by
  have e : ∀ d, hits 0 d (g • x) ↔ hits i d x := by
    intro d
    constructor
    · rintro ⟨y,hy,ny,h⟩
      obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hy
      exact ⟨z,hz,fun t => ny (t ▸ a.zero),(a d z).mp h⟩
    · rintro ⟨z,hz,nz,h⟩
      exact ⟨g • z,Set.mem_smul_set.mpr ⟨z,hz,rfl⟩,
        fun t => nz (MulAction.injective g (t.trans a.zero.symm)),(a d z).mpr h⟩
  have s : inside 0 (g • x) ↔ inside i x := by
    constructor
    · exact fun h z hz => (a _ _).mp (h _ (Set.mem_smul_set.mpr ⟨z,hz,rfl⟩))
    · intro h z hz
      obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hz
      exact (a _ _).mpr (h y hy)
  simp only [height,e,s]

theorem axis_hit (n d : ℕ) :
    hits i d (axes K n) ↔ ∃ j : Index, j.val < n ∧ wt i j ≤ d := by
  constructor
  · rintro ⟨z,hz,nz,h⟩
    obtain ⟨j,e⟩ : ∃ j, z j ≠ 0 := by
      by_contra! t
      exact nz (funext t)
    exact ⟨j,Nat.lt_of_not_ge fun b => e (hz j b),h j e⟩
  · rintro ⟨j,hj,e⟩
    let z : Space K := fun t => if t=j then 1 else 0
    refine ⟨z,?_,?_,?_⟩
    · intro t ht
      exact ite_eq_right (by rintro rfl; omega)
    · intro h
      have := congrFun h j
      simp [z] at this
    · intro t ht
      by_cases h : t=j
      · exact h.symm ▸ e
      · exact False.elim (ht (ite_eq_right h))

theorem axis_inside :
    inside i (axes K 2) ↔ wt i 0 ≤ 1 ∧ wt i 1 ≤ 1 := by
  have aux (j : Index) (hj : j.val < 2) (h : inside i (axes K 2)) : wt i j ≤ 1 := by
    let z : Space K := fun t => if t=j then 1 else 0
    exact h z (fun t ht => ite_eq_right (by rintro rfl; omega)) j (by simp [z])
  constructor
  · exact fun h => ⟨aux 0 (by decide) h,aux 1 (by decide) h⟩
  · intro h z hz j nj
    have lt : j.val < 2 := Nat.lt_of_not_ge fun k => nj (hz j k)
    rcases (show j=0 ∨ j=1 by rcases (show j.val=0 ∨ j.val=1 by omega) with hj|hj; exact .inl (Fin.ext hj); exact .inr (Fin.ext hj)) with rfl|rfl
    · exact h.1
    · exact h.2

theorem base_height (K : Type) [Field K] (i : ℕ) (b : Bool) :
    height i b (origin K b) = indexHeight b (wt i 0) (wt i 1) := by
  have f (d : ℕ) : hits i d (axes K 1) ↔ wt i 0 ≤ d := by
    rw [axis_hit]
    exact ⟨fun ⟨j,h,e⟩ => (show j=0 by apply Fin.ext; change j.val = 0; omega) ▸ e,fun e => ⟨0,by decide,e⟩⟩
  have p (d : ℕ) : hits i d (axes K 2) ↔ wt i 0 ≤ d ∨ wt i 1 ≤ d := by
    rw [axis_hit]
    constructor
    · rintro ⟨j,h,e⟩
      rcases (show j=0 ∨ j=1 by rcases (show j.val=0 ∨ j.val=1 by omega) with hj|hj; exact .inl (Fin.ext hj); exact .inr (Fin.ext hj)) with rfl|rfl
      · exact .inl e
      · exact .inr e
    · exact fun h => h.elim (fun e => ⟨0,by decide,e⟩) (fun e => ⟨1,by decide,e⟩)
  cases b
  · simp [origin,height,indexHeight,p,axis_inside]
  · simp [origin,height,indexHeight,f]
end PartialEFT.Suzuki.Wilson
