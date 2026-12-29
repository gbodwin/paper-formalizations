import LocalError.Clique

/-! Contextual contrasts at v2 L119–120 and L253–254. -/
noncomputable section
namespace LocalError.Examples
open SimpleGraph Finset Network Clique

theorem potential {V : Type} {N : Network V} (f : V → ℝ) {s t : V}
    (p : N.G.Walk s t) (h : ∀ x y, s(x,y) ∈ p.edges → f y ≤ f x + N.w s(x,y)) :
    f t ≤ f s + N.cost p := by
  induction p with
  | nil => simp
  | @cons a b c _ q ih =>
    rw [cost_cons]
    have h1 := h a b List.mem_cons_self
    have h2 := ih (fun x y he => h x y (List.mem_cons_of_mem _ he))
    linarith

abbrev A := Fin 3
def cut : Finset (Sym2 A) := star 0

def triangle (a : ℝ) (ha : 0 < a) : Network A where
  G := ⊤
  w := fun e => if e = s(1,2) then a else 1
  pos := by intro e; split <;> positivity

variable {a : ℝ}

def chord (ha : 0 < a) : (triangle a ha).G.Walk 1 2 :=
  .cons ((top_adj _ _).mpr (by decide)) .nil

theorem root (ha : 0 < a) (x : A) : (triangle a ha).Route cut 0 x 1 := by
  by_cases hx : x = 0
  · subst x;exact (Network.refl _).weaken zero_le_one
  have ad : (triangle a ha).G.Adj 0 x := (top_adj _ _).mpr (Ne.symm hx)
  have hh : s(0,x) ∈ cut := mem_image_of_mem _ (mem_erase.mpr ⟨hx,mem_univ _⟩)
  have hn : s(0,x) ≠ s((1:A),2) := (by decide : ∀ v : A, s(0,v) ≠ s(1,2)) x
  exact (step ad hh).weaken (by simp [triangle,hn])

theorem avoid (ha : 0 < a) (p : (triangle a ha).G.Walk 1 2) (hp : s(1,2) ∉ p.edges) :
    2 ≤ (triangle a ha).cost p := by
  let f : A → ℕ := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
  have aux : ∀ i j : A, s(i,j) ≠ s(1,2) → f j ≤ f i + 1 := by decide +revert
  have h := potential (N := triangle a ha) (fun i => f i) p (by
    intro i j he
    have ne : s(i,j) ≠ s(1,2) := fun h => hp (h ▸ he)
    simp only [triangle,ne,↓reduceIte]
    exact_mod_cast aux i j ne)
  simpa [f] using h

theorem endpoints (ha : 0 < a) (hu : a ≤ 2) :
    (triangle a ha).Short (chord ha) ∧ (triangle a ha).cost (chord ha) = a ∧
    (triangle a ha).Route cut 1 2 2 ∧
    ∀ p : (triangle a ha).G.Walk 1 2, Uses cut p → 2 ≤ (triangle a ha).cost p := by
  have he : (triangle a ha).cost (chord ha) = a := by simp [chord,triangle]
  refine ⟨?_,he,((root ha 1).symm.trans (root ha 2)).weaken (by norm_num),?_⟩
  · intro p
    rw [he]
    by_cases h : s(1,2) ∈ p.edges
    · have hi := ((peak_bound p).2 _ h).trans (peak_le p)
      simpa [triangle] using hi
    exact hu.trans (avoid ha p h)
  exact fun p hp => avoid ha p fun h => (by decide : s(1,2) ∉ cut) (hp _ h)

/-- Positive improvements of every magnitude strictly between zero and two. -/
theorem tiny (δ : ℝ) (hl : 0 < δ) (hu : δ < 2) :
    let N := triangle (2-δ) (sub_pos.mpr hu)
    N.Valid cut ∧ N.Short (chord (sub_pos.mpr hu)) ∧
    N.cost (chord (sub_pos.mpr hu)) = 2-δ ∧ N.Route cut 1 2 2 ∧
    ∀ p : N.G.Walk 1 2, Uses cut p → 2 ≤ N.cost p :=
  ⟨(star_ok (0:A)).1,endpoints _ (by linarith)⟩

/-- Global +2W with W exactly one, but any prescribed nonnegative stretch can fail. -/
theorem globalGap (K : ℝ) (hk : 0 ≤ K) :
    ∃ N : Network A, (∀ e ∈ N.G.edgeSet, N.w e ≤ 1) ∧
      (∃ e ∈ N.G.edgeSet, N.w e = 1) ∧ N.Additive univ cut 2 ∧
      ∃ p : N.G.Walk 1 2, N.Short p ∧ ¬ N.Route cut 1 2 (K*N.cost p) := by
  let a := 1/(K+1)
  have ha : 0 < a := by unfold a;positivity
  have h1 : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < K+1)).mpr (by linarith)
  let N := triangle a ha
  obtain ⟨hs,he,_,hlo⟩ := endpoints ha (by linarith)
  have hw (e : Sym2 A) : N.w e ≤ 1 := by unfold N triangle;dsimp;split <;> simp [h1]
  refine ⟨N,fun e _ => hw e,⟨s(0,1),N.G.mem_edgeSet.mpr ((top_adj _ _).mpr (by decide)),?_⟩,
    ⟨(star_ok (0:A)).1,?_⟩,chord ha,hs,?_⟩
  · simp [N,triangle]
  · intro z _ p _
    exact ((root ha z.1).symm.trans (root ha z.2)).weaken (by linarith [cost_nonneg p])
  rintro ⟨q,hq,hc⟩
  change (triangle a ha).cost q ≤ K*(triangle a ha).cost (chord ha) at hc
  rw [he] at hc
  have hx : K*a < 2 := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < K+1)]
    linarith
  exact hx.not_ge ((hlo q hq).trans hc)

end LocalError.Examples
