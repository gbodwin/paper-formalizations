import DynamicSpanners.Results

namespace DynamicSpanners
open Finset
abbrev Twin (m : ℕ) := Fin m × Bool

def matching (m : ℕ) : Graph (Twin m) :=
  univ.image fun i : Fin m => ((i,false),(i,true))

variable {m : ℕ}

theorem matching_adj {u v : Twin m} (e : Adj (matching m) u v) : u.1 = v.1 := by
  rcases e with e | e <;> obtain ⟨i,_,a⟩ := mem_image.mp e <;>
    exact (by cases a; rfl)

def leaving (G : Graph (Twin m)) (u : Twin m) := G.filter fun e => e.1 = u

theorem matching_degree (m : ℕ) : ∀ u, (leaving (matching m) u).card ≤ 1 := by
  intro u
  have sub : leaving (matching m) u ⊆ {(u,(u.1,true))} := by
    intro v hv
    obtain ⟨a,rfl⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact mem_singleton_self _
  exact (card_le_card sub).trans (le_of_eq (card_singleton _))

theorem matching_count {A : Graph (Twin m)} {k : ℕ}
    (s : Sub A (matching m)) (c : Covers k (matching m) A) : m ≤ A.card := by
  let indices := A.image (fun e => e.1.1)
  have all : univ ⊆ indices := by
    intro i _
    have e : Adj (matching m) (i,false) (i,true) :=
      .inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    obtain ⟨l,_,w⟩ := c e
    cases w with
    | step e _ =>
      have eq := matching_adj (s e)
      rcases e with e | e
      · exact mem_image.mpr ⟨_,e,rfl⟩
      · exact mem_image.mpr ⟨_,e,eq.symm⟩
  simpa using (card_le_card all).trans card_image_le

/-- A finite obstruction to the literal degree AND size claims in Lemmas 4.1 and 4.3.
Use 2m vertices, s = 2m and d = m. The largest outdegree of the input is one.
The unrounded residual constraint forces zero arcs. -/
theorem matching_obstruction {A R : Graph (Twin m)} {k bound : ℕ} (pos : 0 < m)
    (sub : Sub A (matching m)) (size : A.card ≤ bound) (small : bound < m)
    (residual : ∀ u, (leaving R u).card * (2*m) ≤ 1*m)
    (cover : ∀ ⦃u v⦄, Adj (matching m) u v → Adj R u v ∨ Within A k u v) : False := by
  have void (u v : Twin m) (e : (u,v) ∈ R) : False := by
    have h : 1 ≤ (leaving R u).card := card_pos.mpr ⟨(u,v),mem_filter.mpr ⟨e,rfl⟩⟩
    have := (Nat.mul_le_mul_right (2*m) h).trans (residual u)
    omega
  apply (Nat.not_lt_of_ge size)
  apply small.trans_le
  apply matching_count (k := k) sub
  intro u v e
  exact (cover e).resolve_left fun a => a.elim (void u v) (void v u)

end DynamicSpanners
