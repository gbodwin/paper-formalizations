import ReachabilityPreservers.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

namespace ReachabilityPreservers
open Finset
variable {V : Type*} [DecidableEq V]
variable {G P : Graph V} {p e f d g : V × V} {s : V}

def Cross (G : Graph V) (e : V × V) := ¬Reach G e.2 e.1

structure Collision (G : Graph V) (p : V × V) (s : V) (e f : V × V) : Prop where
  left : Requires G p e
  right : Requires G (s,f.2) f
  head : e.2 = f.2
  diff : e ≠ f
  cross : Cross G e

theorem Collision.forbidden (c : Collision G p s e f) : ¬Reach G s e.1 := by
  intro r
  rcases split f r with t|t
  · apply c.right.2
    change Reach _ s f.2
    rw [← c.head]
    exact t.tail (mem_erase.mpr ⟨c.diff,c.left.parts.2.1⟩)
  all_goals
    apply c.cross
    rw [c.head]
    exact liftReach (erase_subset _ _) t.2.2

theorem Collision.before (c : Collision G p s e f) (k : Collision G p s d g)
    (r : Reach (G.erase e) p.1 d.2) : False := by
  have u : Reach G s d.2 := by rw [k.head]; exact k.right.1
  rcases first e (liftReach (erase_subset _ _) k.left.parts.2.2) with h|h
  · exact c.left.2 (r.trans h)
  · exact c.forbidden (u.trans (liftReach (erase_subset _ _) h))

theorem claim_one (c : Collision G p s e f) (k : Collision G p s d g) :
    e = d ∧ f = g := by
  have h : e = d := by
    by_contra ne
    exact (order c.left ne).elim (c.before k) (k.before c)
  subst d
  exact ⟨rfl,enter_unique c.right k.right (c.head.symm.trans k.head)⟩

theorem Minimal.owners (h : Minimal G P) :
    ∃ w : V × V → V × V, ∀ e ∈ G, w e ∈ P ∧ Requires G (w e) e := by
  exact ⟨fun e => if he : e ∈ G then (h e he).choose else e, fun e he => by
    simp only [he, ↓reduceDIte]; exact (h e he).choose_spec⟩

variable [Fintype V]

theorem internal_bound (h : Minimal G P) {A : Graph V} (ha : A ⊆ G)
    (ret : ∀ e ∈ A, Reach G e.2 e.1) : A.card ≤ 2 * Fintype.card V := by
  classical
  let C := fun x => {y : V | Reach G x y ∧ Reach G y x}
  have nonempty : ∀ x, (C x).Nonempty := fun x => ⟨x,.refl,.refl⟩
  let r := fun x => (nonempty x).choose
  have root (x : V) : Reach G x (r x) ∧ Reach G (r x) x := (nonempty x).choose_spec
  have eqr (e) (he : e ∈ A) : r e.1 = r e.2 := by
    have u := ret e he
    have v : Reach G e.1 e.2 := .single (ha he)
    have ce : C e.1 = C e.2 := Set.ext fun _ =>
      ⟨fun z => ⟨u.trans z.1,z.2.trans v⟩,fun z => ⟨v.trans z.1,z.2.trans u⟩⟩
    unfold r
    have aux (X Y : Set V) (hx : X.Nonempty) (hy : Y.Nonempty) (hxy : X = Y) : hx.choose = hy.choose := by
      subst Y
      rfl
    exact aux _ _ _ _ ce
  let L := fun e : V × V => Requires G (r e.2,e.2) e
  have hl : (A.filter L).card ≤ (univ : Finset V).card := by
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro e he f hf eq
    have t : Requires G (r e.2,e.2) e := (mem_filter.mp he).2
    have z : Requires G (r f.2,f.2) f := (mem_filter.mp hf).2
    rw [← show f.2 = e.2 from eq.symm] at t
    exact enter_unique (by rw [show e.2 = f.2 from eq]; exact t) z eq
  have right (e) (he : e ∈ A.filter (fun e => ¬L e)) : Requires G (e.1,r e.1) e := by
    obtain ⟨hm,hn⟩ := mem_filter.mp he
    refine ⟨(root _).1,fun a => ?_⟩
    apply hn
    refine ⟨(root _).2,fun b => ?_⟩
    rw [eqr e hm] at a
    obtain ⟨p,_,hp⟩ := h e (ha hm)
    exact hp.2 (hp.parts.1.trans ((a.trans b).trans hp.parts.2.2))
  have hr : (A.filter (fun e => ¬L e)).card ≤ (univ : Finset V).card := by
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro e he f hf eq
    have t := right e he
    exact exit_unique t (by rw [show e.1 = f.1 from eq]; exact right f hf) eq
  rw [two_mul,← card_univ,← card_filter_add_card_filter_not L (s := A)]
  exact Nat.add_le_add hl hr

theorem cross_bound (h : Minimal G P) {S : Finset V} (src : ∀ p ∈ P, p.1 ∈ S)
    {A : Graph V} (ha : A ⊆ G) (hc : ∀ e ∈ A, Cross G e) :
    A.card ^ 2 ≤ Fintype.card V * (A.card + P.card * S.card) := by
  obtain ⟨w,hw⟩ := h.owners
  let B := (A ×ˢ A).filter (fun z => z.1.2 = z.2.2)
  let L := fun z : (V × V) × (V × V) => z.1 = z.2
  have diag : (B.filter L).card ≤ A.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · exact fun _ hz => (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    · intro x hx y hy eq
      have a : x.1 = x.2 := (mem_filter.mp hx).2
      have b : y.1 = y.2 := (mem_filter.mp hy).2
      exact Prod.ext eq (a.symm.trans (eq.trans b))
  let C := B.filter (fun z => ¬L z)
  have data (z) (hz : z ∈ C) :
      (w z.1,(w z.2).1) ∈ P ×ˢ S ∧ Collision G (w z.1) (w z.2).1 z.1 z.2 := by
    obtain ⟨hz,ne⟩ := mem_filter.mp hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨a,b⟩ := hw _ (ha h1)
    obtain ⟨c,d⟩ := hw _ (ha h2)
    exact ⟨mem_product.mpr ⟨a,src _ c⟩,b,d.enter,eq,ne,hc _ h1⟩
  have off : C.card ≤ (P ×ˢ S).card := by
    refine card_le_card_of_injOn (fun z => (w z.1,(w z.2).1)) (fun z hz => (data z hz).1) ?_
    intro x hx y hy eq
    have a := (data x hx).2
    have b := (data y hy).2
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    rw [l,r] at a
    exact Prod.ext (claim_one a b).1 (claim_one a b).2
  have hb : B.card ≤ A.card + P.card * S.card := by
    rw [← card_filter_add_card_filter_not L, ← card_product]
    exact Nat.add_le_add diag off
  let d := fun v => (A.filter (fun e => e.2 = v)).card
  have m : A.card = ∑ v, d v :=
    card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)
  have m2 : B.card = ∑ v, d v ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z => z.1.2) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun v _ => ?_)
    unfold d
    rw [sq,← card_product]
    congr 1
    ext z
    simp only [B,mem_filter,mem_product]
    grind
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => 1) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,← m,← m2] at cs
  exact cs.trans (Nat.mul_le_mul_left _ hb)

theorem theorem_one_minimal (h : Minimal G P) {S : Finset V} (src : ∀ p ∈ P, p.1 ∈ S) :
    G.card ≤ 3 * Fintype.card V + Nat.sqrt (Fintype.card V * (P.card * S.card)) := by
  classical
  let L := fun e : V × V => Reach G e.2 e.1
  have i := internal_bound h (filter_subset L G) (fun _ he => (mem_filter.mp he).2)
  have j := cross_bound h src (filter_subset (fun e => ¬L e) G) (fun _ he => (mem_filter.mp he).2)
  let m := (G.filter (fun e => ¬L e)).card
  let n := Fintype.card V
  have bound : m ≤ n + Nat.sqrt (n * (P.card * S.card)) := by
    by_cases le : m ≤ n
    · omega
    have mn : n ≤ m := by omega
    have mm : m ^ 2 ≤ n * (m + P.card * S.card) := j
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le mn
    rw [hx] at mm ⊢
    exact Nat.add_le_add_left (Nat.le_sqrt.mpr (by nlinarith)) _
  have := card_filter_add_card_filter_not (s := G) L
  unfold n m at bound
  omega

theorem theorem_one (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S) :
    ∃ H, Preserves G H P ∧
      H.card ≤ 3 * Fintype.card V + Nat.sqrt (Fintype.card V * (P.card * S.card)) := by
  obtain ⟨H,h,m⟩ := minimal_exists G P
  exact ⟨H,h,theorem_one_minimal m src⟩

end ReachabilityPreservers
