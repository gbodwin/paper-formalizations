import Weights
noncomputable section
set_option autoImplicit false
namespace BBW.Ties
variable {V : Type} {x y : V} {E : V → V → Prop} {h g : Weight V}
def rev (w : Weight V) : Weight V := fun a b => w b a
def combine (w : Weight V) : Weight V := fun a b => w a b + w b a

theorem combine_cost (p : Walk E x y) :
    p.cost (combine h) = p.cost h + p.cost (rev h) := by
  induction p with
  | nil => simp [Walk.cost]
  | cons _ _ ih =>
    rw [Walk.cost,Walk.cost,Walk.cost,ih]
    unfold combine rev
    ring

theorem pair_bound (sym : ∀ u v, E u v → E v u) {r : ℝ}
    (bd : ∀ ⦃a b c d⦄, E a b → E c d → h a b ≤ r * h c d)
    {a b c d : V} (e : E a b) (f : E c d) :
    combine h a b ≤ r * combine h c d := by
  unfold combine
  rw [mul_add]
  exact add_le_add (bd e f) (bd (sym _ _ e) (sym _ _ f))

theorem snoc {z : V} (q : Walk E y x) (e : E x z) :
    (q.append (.cons e (.nil z))).nodes = q.nodes ++ [z] ∧
    ∀ w : Weight V, (q.append (.cons e (.nil z))).cost w = q.cost w + w x z := by
  induction q with
  | nil => simp [Walk.append,Walk.nodes,Walk.cost]
  | cons _ _ ih => simp [Walk.append,Walk.nodes,Walk.cost,(ih e).1,(ih e).2,add_assoc]

theorem reverseWalk (sym : ∀ u v, E u v → E v u) (p : Walk E x y) :
    ∃ q : Walk E y x, q.nodes = p.nodes.reverse ∧
      ∀ w : Weight V, q.cost w = p.cost (rev w) := by
  induction p with
  | nil => exact ⟨.nil _,by simp [Walk.nodes],fun _ => rfl⟩
  | cons e _ ih =>
    obtain ⟨q,n,c⟩ := ih
    have s := snoc q (sym _ _ e)
    refine ⟨_,s.1.trans ?_,?_⟩
    · rw [n,Walk.nodes,List.reverse_cons]
    · intro w; rw [s.2,c,Walk.cost,add_comm]; rfl

theorem reversePath (sym : ∀ u v, E u v → E v u) (p : Path E x y) :
    ∃ q : Path E y x, ∀ w : Weight V, q.val.cost w = p.val.cost (rev w) := by
  obtain ⟨q,n,c⟩ := reverseWalk sym p.val
  exact ⟨⟨q,by rw [n]; exact List.nodup_reverse.mpr p.property⟩,c⟩

theorem reflected (sym : ∀ u v, E u v → E v u) (gsym : rev g = g)
    (ph : Preserves E g h) : Preserves E g (rev h) := by
  intro a b p minp t
  obtain ⟨q,c⟩ := reversePath sym p
  obtain ⟨s,f⟩ := reversePath sym t
  have mq : Shortest h q := by
    intro r
    obtain ⟨z,d⟩ := reversePath sym r
    have l := minp z
    rw [d] at l
    rw [c]
    exact l
  have l := ph q mq s
  rw [c,f,gsym] at l
  exact l

/-- Sufficient repair for footnote 3. Require a unique minimizer in the
input to the directed black box, for example after symmetric tie-breaking. -/
theorem repaired [Fintype V] (sym : ∀ u v, E u v → E v u) (gsym : rev g = g)
    (un : ∀ ⦃u v⦄ (p q : Path E u v), Shortest g p → Shortest g q → p = q)
    (ph : Preserves E g h) : Preserves E g (combine h) := by
  intro a b p mp
  obtain ⟨q,hq⟩ := shortest_exists h p
  obtain ⟨r,hr⟩ := shortest_exists (rev h) p
  have eq := un q r (ph q hq) (reflected sym gsym ph r hr)
  subst r
  have l := mp q
  rw [combine_cost,combine_cost] at l
  apply ph p
  intro z
  exact le_trans (by linarith [hr p] : p.val.cost h ≤ q.val.cost h) (hq z)

end BBW.Ties
