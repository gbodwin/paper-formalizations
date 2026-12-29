import PathDiscrepancy.Join
import PathDiscrepancy.Keys

/-! Lemma 7.2. A tree has a unique simple path from every vertex to a
chosen root. Derive the parent orientation, then telescope a potential
on the two legs of an arbitrary simple path. -/
namespace PathDiscrepancy.Tree
open Ordered
variable {V : Type*} {a : V → V → Prop} {r x y : V} {b : V → List V}

structure Rooted (a : V → V → Prop) (r : V) (b : V → List V) : Prop where
  sym : ∀ x y, a x y → a y x
  path : ∀ x, route a x r (b x)
  simple : ∀ x, (b x).Nodup
  only : ∀ x p, route a x r p → p.Nodup → p = b x

theorem rooted (sym : ∀ x y, a x y → a y x)
    (tree : ∀ x, ∃! p, route a x r p ∧ p.Nodup) :
    ∃ b, Rooted a r b := by
  choose b hb using fun x => (tree x).exists
  exact ⟨b,sym,fun x => (hb x).1,fun x => (hb x).2,
    fun x p hp nd => (tree x).unique ⟨hp,nd⟩ (hb x)⟩

def down (b : V → List V) (x y : V) := b y = y :: b x

theorem Rooted.extend (h : Rooted a r b) (adj : a x y) (fresh : x ∉ b y) : down b y x := by
  apply (h.only x (x::b y) _ (List.nodup_cons.mpr ⟨fresh,h.simple y⟩)).symm
  obtain ⟨head,last,chain⟩ := h.path y
  obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp head
  rw [e] at last chain ⊢
  exact ⟨rfl,last,List.isChain_cons_cons.mpr ⟨adj,chain⟩⟩

theorem Rooted.orient (h : Rooted a r b) (adj : a x y) (ne : x ≠ y) :
    down b x y ∨ down b y x := by
  by_cases mem : x ∈ b y
  · obtain ⟨l,t,e⟩ := List.append_of_mem mem
    have hp := h.path y
    have nd := h.simple y
    rw [e] at hp nd
    have sub : route a x r (x::t) :=
      ⟨rfl,by simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hp.2.1,
        (List.isChain_split.mp hp.2.2).2⟩
    have eq := h.only x _ sub (List.nodup_append.mp nd).2.1
    apply Or.inl
    apply h.extend (h.sym _ _ adj)
    rw [← eq]
    cases l with
    | nil => exact False.elim (ne (Option.some.inj hp.1))
    | cons z l =>
      have same : z = y := Option.some.inj hp.1
      subst z
      exact fun hy => (List.nodup_cons.mp nd).1 (List.mem_append_right _ hy)
  exact .inr (h.extend adj mem)

theorem down.parent (h : down b x y) (g : Rooted a r b) {z : V} (k : down b z y) : x = z := by
  have eq := (List.cons.inj (h.symm.trans k)).2
  exact Option.some.inj (((g.path x).1.symm.trans (congrArg List.head? eq)).trans (g.path z).1)

def charge (u : V → ℤ) (w : Sym2 V → ℤ) (p : List V) :=
  (p.map u).sum + ((Edges.edges p).map w).sum

theorem split_charge (u : V → ℤ) (w : Sym2 V → ℤ) (x y : V) (t : List V) :
    charge u w (x::y::t) = u x + w s(x,y) + charge u w (y::t) := by
  change u x + ((y::t).map u).sum + (w s(x,y) + ((Edges.edges (y::t)).map w).sum) = _
  unfold charge
  omega

theorem telescope (g : Rooted a r b) (u : V → ℤ) (w : Sym2 V → ℤ) (H : V → ℤ)
    (bound : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (small : ∀ x, -1 ≤ u x ∧ u x ≤ 1)
    (d : ∀ x y, down b x y → u y + w s(x,y) = H y - H x)
    (x : V) (t : List V) (nd : (x::t).Nodup) (walk : (x::t).IsChain a) :
    ∃ z : V, -3 ≤ charge u w (x::t) - H x - H z ∧
      charge u w (x::t) - H x - H z ≤ 1 ∧
      (∀ v, down b v x → v ∉ x::t → charge u w (x::t) = u x - H x + H z) := by
  induction t generalizing x with
  | nil =>
    have s : charge u w [x] = u x := by simp [charge,Edges.edges,pairs]
    rw [s]
    have := bound x
    have := small x
    exact ⟨x,by omega,by omega,fun _ _ _ => by omega⟩
  | cons y t ih =>
    obtain ⟨fresh,simple⟩ := List.nodup_cons.mp nd
    obtain ⟨adj,chain⟩ := List.isChain_cons_cons.mp walk
    obtain ⟨z,lo,hi,leg⟩ := ih y simple chain
    rw [split_charge]
    have ne : x ≠ y := fun e => fresh (List.mem_cons.mpr (.inl e))
    rcases g.orient adj ne with h|h
    · have val := leg x h fresh
      have := d x y h
      have := small x
      have := bound x
      exact ⟨z,by omega,by omega,fun _ _ _ => by omega⟩
    · have up := d y x h
      rw [Sym2.eq_swap] at up
      refine ⟨z,by omega,by omega,fun v k f => ?_⟩
      exact False.elim (f (by rw [k.parent g h]; simp))

theorem uniform (g : Rooted a r b) (u : V → ℤ) (w : Sym2 V → ℤ) (H : V → ℤ)
    (bound : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (small : ∀ x, -1 ≤ u x ∧ u x ≤ 1)
    (d : ∀ x y, down b x y → u y + w s(x,y) = H y - H x)
    (p : List V) (nd : p.Nodup) (walk : p.IsChain a) : |charge u w p| ≤ 3 := by
  cases p with
  | nil => simp [charge,Edges.edges,pairs]
  | cons x t =>
    obtain ⟨z,lo,hi,_⟩ := telescope g u w H bound small d x t nd walk
    have := bound x
    have := bound z
    rw [abs_le]
    omega

end PathDiscrepancy.Tree
