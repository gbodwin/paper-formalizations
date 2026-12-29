import EndToEnd
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def D (c : Config) (m : Mem) (x : Node c) := rd m 8 (loc x)
def predAt (c : Config) (m : Mem) (x : Node c) := rd m 9 (loc x)
noncomputable abbrev W (c : Config) := Flow.residualPrice (graph c)
def A (c : Config) (m : Mem) (x y : Node c) := rd m 7 (addr c x y)
structure DataOK (f : Flow (graph c) k i) (m : Mem) : Prop where
  caps : ∀ x y, rd m 5 (addr c x y) = capacity (graph c) k x y
  gains : ∀ x y, rd m 6 (addr c x y) = gainAt c x y
  val : A c m = f.amount

structure Good (f : Flow (graph c) k i) (m : Mem) : Prop extends DataOK f m where
  bound : ∀ x, D c m x ≤ 4*dim c
  path : ∀ x, D c m x < 4*dim c → ∃ p : DWalk .source x,
    Allowed f.residual p ∧ (D c m x : ℤ) = dim c + weight (W c) p
  stamps : ∃ σ : Node c → ℕ, ∀ y, y ≠ .source → D c m y < 4*dim c →
    ∃ x, predAt c m y = loc x ∧ f.residual x y ∧ D c m x < 4*dim c ∧
      ((D c m x : ℤ) + W c x y < D c m y ∨
       (D c m x : ℤ) + W c x y = D c m y ∧ σ x < σ y)

theorem card_dim (c : Config) : Fintype.card (Node c) = dim c := by
  unfold Node;rw [vertex_count,Fintype.card_fin];rfl

theorem Good.positive (g : Good f m) (ac : Acyclic (graph c)) (opt : f.IsMinCost)
    (x : Node c) : 0 < D c m x := by
  by_cases h : D c m x < 4*dim c
  · obtain ⟨p,hp,e⟩ := g.path x h
    obtain ⟨q,hq,sq,le⟩ := no_heavier_path _ _ (cycles ac opt) p hp
    have l := sq.length_lt
    rw [card_dim] at l
    have lo := lower_bound _ _ (b:=1) (fun a b h => (unit_cost ac (f:=f) a b h).1) q hq
    simp only [Nat.cast_one,neg_one_mul] at lo
    unfold W at e
    omega
  unfold dim at h;omega

theorem Good.drop (g : Good f m) (ac : Acyclic (graph c)) (e : f.residual x y)
    (fin : D c m x < 4*dim c) {v : ℕ} (eq : (v : ℤ) = D c m x + W c x y)
    (better : v < D c m y) (b : DataOK f t)
    (d : ∀ j, D c t j = if j=y then v else D c m j)
    (p : ∀ j, predAt c t j = if j=y then loc x else predAt c m j) :
    Good f t := by
  have ne : x ≠ y := by rintro rfl;exact f.residual_irreflexive ac _ e
  have sy := g.bound y
  refine ⟨b,fun j => ?_,fun j hj => ?_,?_⟩
  · rw [d];split
    · omega
    exact g.bound j
  · rw [d] at hj ⊢
    split at hj
    · rename_i h;subst j
      obtain ⟨q,hq,wt⟩ := g.path x fin
      let r : DWalk x y := .cons (by simpa using ne) .nil
      have hr : Allowed f.residual r := (allowed_cons _ _ _).mpr ⟨e,allowed_nil _ _⟩
      refine ⟨q.append r,(allowed_append _ _ _).mpr ⟨hq,hr⟩,?_⟩
      simp only [ite_true,weight_append,r,weight];omega
    rename_i h;rw [ite_eq_right h];exact g.path j hj
  obtain ⟨σ,s⟩ := g.stamps
  refine ⟨fun z => if z=y then σ x+1 else σ z,fun j nj hj => ?_⟩
  rw [d] at hj
  by_cases h : j=y
  · subst j
    refine ⟨x,by rw [p,ite_eq_left rfl],e,by rw [d,ite_eq_right ne];exact fin,Or.inr ?_⟩
    simp only [d,ite_true,ite_eq_right ne];exact ⟨eq.symm,by omega⟩
  rw [ite_eq_right h] at hj
  obtain ⟨a,pa,ea,fa,la⟩ := s j nj hj
  refine ⟨a,by rw [p,ite_eq_right h];exact pa,ea,?_,?_⟩
  · rw [d];split <;> omega
  simp only [d,ite_eq_right h]
  by_cases he : a=y
  · subst a;rw [ite_eq_left rfl];left;omega
  simp only [ite_eq_right he];exact la
end ShortcutRAM.Dense
