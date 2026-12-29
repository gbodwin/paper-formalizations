import Better.Excursion

namespace Better.Balls
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y : V} {n D A : ℕ}
  {B : Set (V × ℕ)}

/-- Additive stretch in the extended metric. -/
def Spans (G H : SimpleGraph V) (A : ℕ) :=
  H ≤ G ∧ ∀ x y, H.edist x y ≤ G.edist x y + A

def Cheap (G H : SimpleGraph V) (B : Set (V × ℕ)) (D : ℕ) :=
  ∀ c r, (c,r) ∈ B → ∀ u ∈ ball G c r, ∀ v ∈ ball G c r, H.edist u v ≤ D

omit [Fintype V] in
theorem combine {u v z : V} {a b k : ℕ}
    (l : H.edist u v ≤ a) (r : H.edist v z ≤ b) (h : a+b ≤ k) :
    H.edist u z ≤ k := by
  apply ((H.edist_triangle (u := u) (v := v) (w := z)).trans (add_le_add l r)).trans
  rw [← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr h

theorem exit (sub : H ≤ G) (init : ∀ c r, (c,r) ∈ B → LayerExact G H c r)
    (cheap : Cheap G H B D) (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, (missing H w).card ≤ (missing H v).card)
    {i : ℕ} (hi : i < n) (miss : ¬H.Adj (w.atV i) (w.atV (i+1)))
    (left : ¬H.edist x (w.atV (i+1)) ≤ D)
    (right : ¬H.edist (w.atV i) y ≤ D) :
    Free G B (w.atV i) ∧ Free G B (w.atV (i+1)) := by
  have nc (c r) (hc : (c,r) ∈ B) (l : w.atV i ∈ ball G c r)
      (u : w.atV (i+1) ∈ ball G c r) : False := by
    rcases inside_missing sub h w opt hi miss (init c r hc) l u with a|a
    · exact left (cheap c r hc x (in_ball.mpr a.le) _ u)
    exact right (cheap c r hc _ l y (in_ball.mpr a.le))
  have edge := mem_arcs.mp (w.step i hi)
  exact ⟨fun c r hc e => nc c r hc (in_ball.mpr e.le) (inner_step e edge),
    fun c r hc e => nc c r hc (inner_step e edge.symm) (in_ball.mpr e.le)⟩

/-- Repaired Lemma 19. The first failing prefix and the final failing
suffix supply free endpoints even if the original endpoints are inside
bottleneck balls. There is no assumption that a free vertex exists. -/
theorem lemma_nineteen (sub : H ≤ G) (init : ∀ c r, (c,r) ∈ B → LayerExact G H c r)
    (cheap : Cheap G H B D)
    (complete : ∀ u v, Free G B u → Free G B v → H.edist u v ≤ G.edist u v + A) :
    Spans G H (2*D+A) := by
  classical
  refine ⟨sub,?_⟩
  intro x y
  by_cases hr : G.Reachable x y
  case neg =>
    rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
    exact le_top
  obtain ⟨t,e⟩ := hr.exists_walk_length_eq_edist
  let n := t.length
  have h : G.edist x y = n := e.symm
  obtain ⟨w,opt⟩ := least_missing H h
  rw [h,← Nat.cast_add]
  by_contra fail
  let good := fun i => H.edist x (w.atV i) ≤ ↑(i+D)
  have zero : good 0 := by simp [good,w.first]
  let i := Nat.findGreatest good n
  have pre : H.edist x (w.atV i) ≤ ↑(i+D) := Nat.findGreatest_spec (Nat.zero_le n) zero
  have hi : i < n := by
    have ib : i ≤ n := Nat.findGreatest_le _
    by_contra! bad
    have eq : i = n := by omega
    rw [eq,w.last] at pre
    exact fail (pre.trans (ENat.natCast_le_natCast.mpr (by omega)))
  have badPre : ¬H.edist x (w.atV (i+1)) ≤ ↑(i+1+D) :=
    Nat.findGreatest_is_greatest (P := good) (show i < i+1 by omega) hi
  have mi : ¬H.Adj (w.atV i) (w.atV (i+1)) := by
    intro he
    have hd : H.edist (w.atV i) (w.atV (i+1)) ≤ ↑(1:ℕ) := by
      simp [SimpleGraph.edist_eq_one_iff_adj.mpr he]
    exact badPre (combine pre hd (by omega))
  have fi := (exit sub init cheap h w opt hi mi
    (fun he => badPre (he.trans (ENat.natCast_le_natCast.mpr (by omega))))
    (fun he => fail (combine pre he (by omega)))).1
  let goodS := fun j => i ≤ j ∧ H.edist (w.atV j) y ≤ ↑(n-j+D)
  have last : goodS n := by simp [goodS,w.last,hi.le]
  have ex : ∃ j, goodS j := ⟨_,last⟩
  let j := Nat.find ex
  obtain ⟨ij,suf⟩ : goodS j := Nat.find_spec ex
  have jn : j ≤ n := Nat.find_min' ex last
  have lt : i < j := by
    by_contra! bad
    have je : j = i := by omega
    rw [je] at suf
    exact fail (combine pre suf (by omega))
  have badS : ¬H.edist (w.atV (j-1)) y ≤ ↑(n-(j-1)+D) :=
    fun he => Nat.find_min ex (show j-1 < j by omega) ⟨by omega,he⟩
  have sj : j-1+1 = j := by omega
  have mj : ¬H.Adj (w.atV (j-1)) (w.atV (j-1+1)) := by
    rw [sj]
    intro he
    have hd : H.edist (w.atV (j-1)) (w.atV j) ≤ ↑(1:ℕ) := by
      simp [SimpleGraph.edist_eq_one_iff_adj.mpr he]
    exact badS (combine hd suf (by omega))
  have fj : Free G B (w.atV j) := by
    have v := (exit sub init cheap h w opt (show j-1 < n by omega) mj
      (fun he => fail (combine (by rwa [sj] at he : H.edist x (w.atV j) ≤ D) suf (by omega)))
      (fun he => badS (he.trans (ENat.natCast_le_natCast.mpr (by omega))))).2
    rwa [sj] at v
  have mid := complete _ _ fi fj
  rw [segment_distance h w ij jn,← Nat.cast_add] at mid
  exact fail (combine (combine pre mid (le_refl _)) suf (by omega))

end Better.Balls
