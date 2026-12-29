import PathDiscrepancy.Leaves

namespace PathDiscrepancy.Leaves
open Finset Ordered Shortcuts
variable {V R : Type*} {a : V → V → Prop} {x y : V}

theorem from_tip {q : List (V × Bool)} {z : V × Bool} (ne : tip x ≠ z)
    (h : route (link a) (tip x) z q) :
    ∃ p, q = tip x :: p ∧ route (link a) (core x) z p := by
  obtain ⟨p,rfl⟩ := List.head?_eq_some_iff.mp h.1
  cases p with
  | nil => exact (ne (Option.some.inj h.2.1)).elim
  | cons u t =>
    obtain ⟨e,ch⟩ := List.isChain_cons_cons.mp h.2.2
    exact ⟨u::t,rfl,congrArg some (show u = core x from e),
      by simpa using h.2.1,ch⟩

theorem peel (sym : ∀ u v, a u v → a v u) {q : List (V × Bool)}
    (ne : x ≠ y) (h : route (link a) (tip x) (tip y) q) :
    ∃ p, q = tip x :: (p ++ [tip y]) ∧ route (link a) (core x) (core y) p := by
  obtain ⟨p,rfl,hp⟩ := from_tip (x := x) (z := tip y) (fun e => ne (congrArg Prod.fst e)) h
  obtain ⟨r,eq,hr⟩ := from_tip (x := y) (z := core x) (by simp [tip,core]) (route_reverse (symmetric sym) hp)
  refine ⟨r.reverse,?_,route_reverse (symmetric sym) hr⟩
  have e := congrArg List.reverse eq
  simp at e
  rw [e]

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {w : V → V → R} {T : V → V → List V}

omit [IsStrictOrderedRing R] in
theorem connected (h : System a w T) (u v : V × Bool) : Reach (link a) u v := by
  have touch (x : V × Bool) : Reach (link a) x (core x.1) := by
    rcases x with ⟨x,_|_⟩
    · exact .refl _ _
    exact (Reach.refl _ _).pre (show link a (tip x) (core x) from rfl)
  have m : Reach (link a) (core u.1) (core v.1) := ⟨_,push (h.shortest u.1 v.1).1⟩
  exact ((touch u).trans m).trans ((touch v).turn (symmetric h.sym))

variable [Fintype V] [DecidableEq V]

theorem attach (h : System a w T) :
    ∃ (d : V × Bool → V × Bool → R) (Q : V × Bool → V × Bool → List (V × Bool)),
      System (link a) d Q ∧
      ∀ x y, x ≠ y → Q (tip x) (tip y) = tip x :: ((T x y).map core ++ [tip y]) := by
  have pos : ∀ u v, link a u v → 0 < tariff w u v := by
    rintro ⟨u,_|_⟩ ⟨v,_|_⟩ e
    · exact h.pos u v e
    · exact zero_lt_one
    · exact zero_lt_one
    exact zero_lt_one
  have sym : ∀ u v, tariff w u v = tariff w v u := by
    rintro ⟨u,_|_⟩ ⟨v,_|_⟩ <;> simp [tariff,h.weights u v]
  obtain ⟨d,hd,Q,ht,keep⟩ := tie_break pos sym (connected h)
  have sys : System (link a) d Q := ⟨symmetric h.sym,hd.sym,hd.pos,ht⟩
  refine ⟨d,Q,sys,fun x y ne => ?_⟩
  obtain ⟨p,e,hp⟩ := peel h.sym ne (ht (tip x) (tip y)).1
  have inf : p <:+: Q (tip x) (tip y) := ⟨[tip x],[tip y],by simp [e]⟩
  have g := (geodesic hd.pos (ht _ _)).infix inf
  have eq := sys.identify g ⟨hp.1,hp.2.1⟩
  rw [keep _ _ _ (protect (h.shortest x y))] at eq
  rw [e,eq]

end PathDiscrepancy.Leaves
