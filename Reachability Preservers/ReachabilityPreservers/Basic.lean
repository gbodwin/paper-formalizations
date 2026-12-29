import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Logic.Relation

namespace ReachabilityPreservers
open Finset Relation
variable {V : Type*} [DecidableEq V]
abbrev Graph (V : Type*) := Finset (V × V)
abbrev Reach (G : Graph V) := ReflTransGen (fun a b => (a,b) ∈ G)

def Preserves (G H P : Graph V) : Prop :=
  H ⊆ G ∧ ∀ p ∈ P, Reach G p.1 p.2 → Reach H p.1 p.2

def Requires (G : Graph V) (p e : V × V) : Prop :=
  Reach G p.1 p.2 ∧ ¬ Reach (G.erase e) p.1 p.2

def Minimal (G P : Graph V) : Prop :=
  ∀ e ∈ G, ∃ p ∈ P, Requires G p e

variable {G H P : Graph V} {a b : V} {p e f : V × V}

omit [DecidableEq V] in
theorem liftReach (sub : G ⊆ H) (h : Reach G a b) : Reach H a b := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (sub h)

omit [DecidableEq V] in
theorem substitute (h : Reach G a b) (rep : ∀ e ∈ G, Reach H e.1 e.2) : Reach H a b := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (rep _ h)

omit [DecidableEq V] in
theorem Preserves.trans {K : Graph V} (h : Preserves G H P) (k : Preserves H K P) :
    Preserves G K P :=
  ⟨k.1.trans h.1, fun p hp r => k.2 p hp (h.2 p hp r)⟩

open scoped Classical
open scoped Classical in
noncomputable def blocked (G P : Graph V) : Graph V :=
  G.filter fun e => ¬ Preserves G (G.erase e) P

theorem mem_blocked {e : V × V} :
    e ∈ blocked G P ↔ e ∈ G ∧ ¬Preserves G (G.erase e) P := mem_filter

theorem blocked_sub (p : Preserves G H P) : blocked G P ⊆ H := by
  intro e he
  by_contra hn
  apply (mem_blocked.mp he).2
  exact ⟨erase_subset _ _,fun z hz r =>
    liftReach (fun a ha => mem_erase.mpr ⟨fun eq => hn (eq ▸ ha),p.1 ha⟩) (p.2 z hz r)⟩

open scoped Classical in
noncomputable def prune (P : Graph V) : List (V × V) → Graph V → Graph V
  | [], G => G
  | e :: es, G => prune P es (if e ∈ blocked G P then G else G.erase e)

theorem prune_spec (P : Graph V) (es : List (V × V)) (G : Graph V) :
    Preserves G (prune P es G) P ∧
    ∀ e ∈ es, e ∈ prune P es G → ∃ p ∈ P, Requires (prune P es G) p e := by
  induction es generalizing G with
  | nil => exact ⟨⟨by rfl,fun _ _ => id⟩,by simp⟩
  | cons e es ih =>
    rw [prune]
    split
    next h =>
      obtain ⟨p,q⟩ := ih G
      refine ⟨p,fun f hf h' => ?_⟩
      rcases List.mem_cons.mp hf with rfl|a
      · by_contra hn
        apply (mem_blocked.mp h).2
        refine ⟨erase_subset _ _,fun z hz r => ?_⟩
        apply liftReach (erase_subset_erase _ p.1)
        exact Classical.byContradiction (fun u => hn ⟨z,hz,p.2 z hz r,u⟩)
      · exact q _ a h'
    next h =>
      obtain ⟨p,q⟩ := ih (G.erase e)
      have a : Preserves G (G.erase e) P := by
        by_cases he : e ∈ G
        · exact Classical.byContradiction fun t => h (mem_blocked.mpr ⟨he,t⟩)
        rw [erase_eq_of_notMem he]
        exact ⟨by rfl,fun _ _ => id⟩
      refine ⟨a.trans p,fun f hf h' => ?_⟩
      rcases List.mem_cons.mp hf with rfl|b
      · exact ((mem_erase.mp (p.1 h')).1 rfl).elim
      · exact q _ b h'

theorem decremental (G P : Graph V) :
    Preserves G (prune P G.toList G) P ∧ Minimal (prune P G.toList G) P := by
  obtain ⟨p,q⟩ := prune_spec P G.toList G
  exact ⟨p,fun e h => q e (mem_toList.mpr (p.1 h)) h⟩

theorem minimal_exists (G P : Graph V) : ∃ H, Preserves G H P ∧ Minimal H P :=
  ⟨_,decremental G P⟩

theorem split (e : V × V) (h : Reach G a b) :
    Reach (G.erase e) a b ∨
      (Reach G a e.1 ∧ e ∈ G ∧ Reach (G.erase e) e.2 b) := by
  induction h with
  | refl => exact .inl .refl
  | @tail x y h hxy ih =>
    by_cases he : (x,y) = e
    · subst e
      exact .inr ⟨h,hxy,.refl⟩
    have hy : (x,y) ∈ G.erase e := mem_erase.mpr ⟨he,hxy⟩
    rcases ih with h'|⟨r,s,t⟩
    · exact .inl (h'.tail hy)
    · exact .inr ⟨r,s,t.tail hy⟩

theorem first (e : V × V) (h : Reach G a b) :
    Reach (G.erase e) a b ∨ Reach (G.erase e) a e.1 := by
  induction h with
  | refl => exact .inl .refl
  | @tail x y _ hxy ih =>
    rcases ih with r|r
    · by_cases he : (x,y) = e
      · subst e
        exact .inr r
      · exact .inl (r.tail (mem_erase.mpr ⟨he,hxy⟩))
    · exact .inr r

theorem Requires.parts (r : Requires G p e) :
    Reach (G.erase e) p.1 e.1 ∧ e ∈ G ∧ Reach (G.erase e) e.2 p.2 := by
  refine ⟨(first e r.1).resolve_left r.2, ?_⟩
  exact ((split e r.1).resolve_left r.2).2

theorem Requires.enter (r : Requires G p e) : Requires G (p.1,e.2) e :=
  ⟨(liftReach (erase_subset _ _) r.parts.1).tail r.parts.2.1,
    fun h => r.2 (h.trans r.parts.2.2)⟩

theorem Requires.exit (r : Requires G p e) : Requires G (e.1,p.2) e :=
  ⟨.head r.parts.2.1 (liftReach (erase_subset _ _) r.parts.2.2),
    fun h => r.2 (r.parts.1.trans h)⟩

theorem first_two (e f : V × V) (ne : e ≠ f) (h : Reach G a b) :
    Reach (G.erase e) a f.2 ∨ Reach (G.erase f) a e.2 ∨
      Reach ((G.erase e).erase f) a b := by
  induction h with
  | refl => exact .inr (.inr .refl)
  | @tail x y _ hxy ih =>
    rcases ih with t|t|t
    · exact .inl t
    · exact .inr (.inl t)
    by_cases he : (x,y) = e
    · subst e
      by_cases hf : (x,y) = f
      · subst f
        exact (ne rfl).elim
      have s : (G.erase (x,y)).erase f ⊆ G.erase f := erase_subset_erase f (erase_subset _ _)
      exact .inr (.inl ((liftReach s t).tail (mem_erase.mpr ⟨hf,hxy⟩)))
    by_cases hf : (x,y) = f
    · subst f
      exact .inl ((liftReach (erase_subset _ _) t).tail (mem_erase.mpr ⟨he,hxy⟩))
    exact .inr (.inr (t.tail (mem_erase.mpr ⟨hf,mem_erase.mpr ⟨he,hxy⟩⟩)))

theorem order (he : Requires G p e) (ne : e ≠ f) :
    Reach (G.erase e) p.1 f.2 ∨ Reach (G.erase f) p.1 e.2 := by
  rcases first_two e f ne he.1 with h|h|h
  · exact .inl h
  · exact .inr h
  · exact False.elim (he.2 (liftReach (erase_subset _ _) h))

theorem enter_unique (he : Requires G (a,e.2) e) (hf : Requires G (a,f.2) f)
    (eq : e.2 = f.2) : e = f := by
  by_contra ne
  rcases order he ne with r|r
  · exact he.2 (eq.symm ▸ r : Reach _ a e.2)
  · exact hf.2 (eq ▸ r : Reach _ a f.2)

def rev (G : Graph V) : Graph V := G.image Prod.swap

@[simp] theorem mem_rev : e ∈ rev G ↔ e.swap ∈ G := by
  simp [rev, mem_image, Prod.swap_eq_iff_eq_swap]

@[simp] theorem rev_rev : rev (rev G) = G := by ext; simp

theorem flipReach (r : Reach G a b) : Reach (rev G) b a := by
  induction r with
  | refl => exact .refl
  | tail _ h ih => exact .head (mem_rev.mpr h) ih

theorem Requires.flip (h : Requires G p e) : Requires (rev G) p.swap e.swap := by
  refine ⟨flipReach h.1,fun r => h.2 (liftReach ?_ (flipReach r))⟩
  intro x hx
  obtain ⟨hn,hm⟩ := mem_erase.mp (mem_rev.mp hx)
  exact mem_erase.mpr ⟨fun eq => hn (congrArg Prod.swap eq),mem_rev.mp hm⟩

theorem exit_unique (he : Requires G (e.1,a) e) (hf : Requires G (f.1,a) f)
    (eq : e.1 = f.1) : e = f :=
  Prod.swap_injective (enter_unique he.flip hf.flip eq)

end ReachabilityPreservers
