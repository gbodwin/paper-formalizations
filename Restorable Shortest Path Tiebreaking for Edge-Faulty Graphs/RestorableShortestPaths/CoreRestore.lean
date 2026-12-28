import RestorableShortestPaths.CoreSelection

/-!
# The crossing argument (Theorem 19)

At the transition x → y on a surviving shortest walk, suppose the original
choices from s to y and from t to x both use the failed edge. The hop metric
forces opposite orientations. Additivity and antisymmetry turn the bound
from t into a competing walk from s of no greater cost. Uniqueness forces
the competitor to be exactly the chosen walk, contradicting the fault-free
prefix to x. Reversal of the final t-piece is used only for hop lengths.
-/

namespace RestorableShortestPaths

open Lean.Grind Std

universe u w

variable {V : Type u} {W : Type w} {G : Graph V} {s t u v x y : V}
  {p q r : Route V} {e : Arc V} {π : Scheme V} {ρ : Family V} {f : Nat}

theorem exists_minimum {A : Type u} {P : A → Prop} (m : A → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → m a ≤ m b := by
  obtain ⟨a,ha⟩ := h
  suffices ∀ n, ∀ a, P a → m a = n → ∃ a, P a ∧ ∀ b, P b → m a ≤ m b from
    this (m a) a ha rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha hma
    by_cases hl : ∀ b, P b → m a ≤ m b
    · exact ⟨a,ha,hl⟩
    · have he : ∃ b, P b ∧ m b < n := by
        apply Classical.byContradiction
        intro hne
        apply hl
        intro b hb
        rw [hma]
        exact Nat.le_of_not_lt (fun hlt => hne ⟨b,hb,hlt⟩)
      obtain ⟨b,hb,hlt⟩ := he
      exact ih _ hlt b hb rfl

theorem Reach.shortest (h : Reach G s t) : ∃ p, Shortest G s t p := by
  obtain ⟨p,hp,hm⟩ := exists_minimum (P := Walk G s t) List.length h
  exact ⟨p,hp,hm⟩

theorem Graph.delete_swap (G : Graph V) (e : Arc V) : G.delete e.swap = G.delete e := by
  unfold Graph.delete
  congr 1
  funext x y
  simp [SameEdge, or_comm]

theorem Shortest.no_back (hp : Shortest G s t p) (hq : Shortest G s x q)
    (he : (u,v) ∈ p) : (v,u) ∉ q := by
  intro he'
  obtain ⟨a,b,rfl,ha,huv,hb⟩ := hp.walk.cutArc he
  obtain ⟨c,d,rfl,hc,hvu,hd⟩ := hq.walk.cutArc he'
  have hp' : Shortest G s t ((a ++ [(u,v)]) ++ b) := by simpa
  have hq' : Shortest G s x ((c ++ [(v,u)]) ++ d) := by simpa
  have h₁ := (hp'.left (ha.append (.single huv)) hb).min _ hc
  have h₂ := (hq'.left (hc.append (.single hvu)) hd).min _ ha
  simp only [List.length_append,List.length_cons,List.length_nil] at h₁ h₂
  omega

theorem mem_rev (h : (u,v) ∈ p) : (v,u) ∈ rev p := by
  exact List.mem_map.mpr ⟨(u,v),List.mem_reverse.mpr h,rfl⟩

theorem Tiebreaking.self (h : Tiebreaking G π) (s : V) : π s s = [] :=
  (h.hit (Walk.nil s).reach).eq_nil

/-- If the two original shortest pieces survive, replacing the two pieces
of any shortest replacement walk at that vertex cannot increase its length. -/
theorem Tiebreaking.assemble (h : Tiebreaking G π) (hp : Shortest (G.delete e) s t (p ++ q))
    (ha : Walk (G.delete e) s x p) (hb : Walk (G.delete e) x t q)
    (hs : Avoids (π s x) e) (ht : Avoids (π t x) e) : Restores G π e s t := by
  have hsx := ha.of_delete.1.reach
  have htx := hb.reverse.of_delete.1.reach
  have h₁ := h.hit hsx
  have h₂ := h.hit htx
  refine ⟨x,hsx,htx,((h₁.walk.delete hs).append (h₂.walk.delete ht).reverse),?_⟩
  intro a hw
  have hleft := h₁.min _ ha.of_delete.1
  have hright := h₂.min _ hb.reverse.of_delete.1
  have hmin := hp.min _ hw
  simp only [List.length_append,rev_length] at hmin hright ⊢
  omega

section Arithmetic

variable [AddCommMonoid W]

local instance commute : Commutative (fun a b : W => a + b) :=
  ⟨AddCommMonoid.add_comm⟩

local instance associate : Associative (fun a b : W => a + b) :=
  ⟨AddCommMonoid.add_assoc⟩

theorem Antisymmetric.balance {δ : Arc V → W} (ha : Antisymmetric G δ) (base : W)
    (huv : G.adj u v) (hxy : G.adj x y) :
    perturbed base δ (u,v) + perturbed base δ (v,u) =
      perturbed base δ (x,y) + perturbed base δ (y,x) := by
  unfold perturbed
  calc
    _ = (base + base) + (δ (u,v) + δ (v,u)) := by ac_rfl
    _ = (base + base) + (δ (x,y) + δ (y,x)) := by rw [ha huv, ha hxy]
    _ = _ := by ac_rfl

variable [LE W] [IsPreorder W] [OrderedAdd W]

private theorem cross_bound {a a' b b' c d : W} (balance : a + a' = b + b')
    (h : a' + d ≤ c + b') : d + b ≤ a + c := by
  apply (OrderedAdd.add_le_left_iff a').mpr
  calc
    d + b + a' = a' + d + b := by ac_rfl
    _ ≤ c + b' + b := OrderedAdd.add_le_left h _
    _ = c + (b + b') := by ac_rfl
    _ = c + (a + a') := by rw [balance]
    _ = a + c + a' := by ac_rfl

end Arithmetic

variable [AddCommMonoid W] [LE W] [IsPreorder W] [OrderedAdd W]
  {base : W} {δ : Arc V → W}

/-- The key exchange. If both fault orientations were selected, the
competing route via x would be no heavier. The equality case is impossible
because consistency would then make the failed edge part of the prefix to x. -/
theorem Generated.exchange (h : Generated G (perturbed base δ) π) (ha : Antisymmetric G δ)
    (hxy : (G.delete (u,v)).adj x y) (hsy : Reach G s y) (htx : Reach G t x)
    (hs : Avoids (π s x) (u,v)) (hy : (u,v) ∈ π s y) : (v,u) ∉ π t x := by
  intro hx
  have h₁ := h.hit hsy
  have h₂ := h.hit htx
  obtain ⟨a,b,heq,has,huv,hby⟩ := h₁.shortest.walk.cutArc hy
  obtain ⟨c,d,heq',hct,hvu,hdx⟩ := h₂.shortest.walk.cutArc hx
  rw [heq] at h₁
  rw [heq'] at h₂
  have h₃ := h₁.right has (.cons huv hby)
  have h₄ := h₂.right hct (.cons hvu hdx)
  have hle := h₄.min _ (hby.append (.single (G.symm hxy.1)))
  rw [cost_cons, cost_append, cost_single] at hle
  have hle' := cross_bound (ha.balance base huv hxy.1) hle
  have same : d ++ [(x,y)] = (u,v) :: b := by
    apply h₃.unique _ (hdx.append (.single hxy.1))
    rw [cost_append, cost_single, cost_cons]
    exact hle'
  rw [← same, ← List.append_assoc] at h₁
  have hprefix := h₁.left (has.append hdx) (.single hxy.1)
  have hp := (h.hit hprefix.shortest.walk.reach).eq hprefix
  rw [hp] at hs
  rw [heq, ← same, ← List.append_assoc] at hy
  have hfree : Avoids ((a ++ d) ++ [(x,y)]) (u,v) :=
    avoids_append.mpr ⟨hs,avoids_cons.mpr ⟨hxy.2,avoids_nil⟩⟩
  exact hfree.1 hy

theorem Generated.restore_oriented (h : Generated G (perturbed base δ) π)
    (ha : Antisymmetric G δ) (hp : Shortest (G.delete (u,v)) s t p)
    (he : (u,v) ∈ π s t) : Restores G π (u,v) s t := by
  have hst := h.scheme.hit hp.walk.of_delete.1.reach
  have hs : Avoids (π s s) (u,v) := by rw [h.scheme.self]; exact avoids_nil
  have ht : ¬ Avoids (π s t) (u,v) := fun hh => hh.1 he
  obtain ⟨x,y,a,b,rfl,hx,hxy,hy,hfree,hbad⟩ :=
    hp.walk.crossing (fun z => Avoids (π s z) (u,v)) hs ht
  have hsy := (hx.of_delete.1.append (.single hxy.1)).reach
  have hxb := Walk.cons hxy hy
  have htx := hxb.reverse.of_delete.1.reach
  have hy' : (u,v) ∈ π s y := by
    rcases not_avoids.mp hbad with hy' | hy'
    · exact hy'
    · exact False.elim (hst.no_back (h.scheme.hit hsy) he hy')
  have havoid : Avoids (π t x) (u,v) :=
    ⟨hst.reverse.no_back (h.scheme.hit htx) (mem_rev he),
     h.exchange ha hxy hsy htx hfree hy'⟩
  exact h.scheme.assemble hp hx hxb hfree havoid

theorem Generated.restore (h : Generated G (perturbed base δ) π)
    (ha : Antisymmetric G δ) (hr : Reach (G.delete e) s t) : Restores G π e s t := by
  obtain ⟨p,hp⟩ := hr.shortest
  obtain ⟨u,v⟩ := e
  by_cases he : Avoids (π s t) (u,v)
  · have hst := hp.walk.of_delete.1.reach
    refine ⟨t,hst,(Walk.nil _).reach,?_⟩
    rw [h.scheme.self, rev_nil, List.append_nil]
    exact (h.scheme.hit hst).delete he
  · rcases not_avoids.mp he with he | he
    · exact h.restore_oriented ha hp he
    · have hrev : Shortest (G.delete (v,u)) s t p := by
        rw [← Graph.delete_swap G (u,v)] at hp
        exact hp
      have hres := h.restore_oriented ha hrev he
      unfold Restores at hres ⊢
      rw [← Graph.delete_swap G (u,v)]
      exact hres

theorem Generates.restorable (h : Generates G f (perturbed base δ) ρ)
    (ha : Antisymmetric G δ) : Restorable G f ρ := by
  intro F hv hf e _ s t hr
  have hF : Antisymmetric (G.without F) δ :=
    fun hadj => ha ((Graph.without_adj F).mp hadj).1
  exact (h F hv (Nat.le_of_lt hf)).restore hF hr

/-- Theorem 19. Every family generated by an antisymmetric f-fault
tiebreaker has all three coordination properties. Arithmetic is abstract,
so the statement also applies to exact scaled integer weights. -/
theorem theorem19 (hr : ATW G f base δ) (h : Generates G f (perturbed base δ) ρ) :
    RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧ Restorable G f ρ :=
  ⟨h.rpts,h.stable,h.consistent,h.restorable hr.anti⟩

end RestorableShortestPaths
