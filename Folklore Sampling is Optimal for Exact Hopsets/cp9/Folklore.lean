import Sampling

namespace BH.Sample
variable {V : Type}

inductive Directed (E : V → V → Prop) : V → V → ℕ → Prop where
| nil (u) : Directed E u u 0
| cons {u v t m} : E u v → Directed E v t m → Directed E u t (m+1)

def Shortcut (E : V → V → Prop) (H : Finset (V × V)) (D : ℕ) : Prop :=
  (∀ e ∈ H, ∃ m, Directed E e.1 e.2 m) ∧
  ∀ u v, (∃ m, Directed E u v m) → ∃ m ≤ D, Directed (fun a b => E a b ∨ (a,b) ∈ H) u v m

def Free (E : V → V → Prop) : Network V := fun u v w => E u v ∧ w = 0

theorem forget {G : Network V} {E : V → V → Prop} (sub : ∀ {u v w}, G u v w → E u v)
    {u v w l} (p : Route G u v w l) : Directed E u v l.length := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (sub e) ih

theorem free_min {E : V → V → Prop} {u v m} (p : Directed E u v m) : MinCost (Free E) u v 0 := by
  constructor
  · induction p with
    | nil => exact ⟨[],.nil _⟩
    | cons e _ ih => obtain ⟨l,pl⟩ := ih; exact ⟨_,by simpa using Route.cons (G:=Free E) (w:=0) ⟨e,rfl⟩ pl⟩
  · exact fun _ _ a => nonneg (fun _ _ _ e => e.2.ge) a

def Approx (G : Network V) (H : Finset (V × V)) (D : ℕ) (ε : ℝ) : Prop :=
  (∀ e ∈ H, ∃ c, MinCost G e.1 e.2 c) ∧
  ∀ u v w, MinCost G u v w → ∃ c l, Route (Added G H) u v c l ∧ l.length ≤ D ∧ c ≤ (1+ε)*w

variable [Fintype V]

theorem theorem3_approx (G : Network V) (hg : Nonneg G)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hc : Fintype.card V = n) :
    ∃ H : Finset (V × V), H.card ≤ p ∧ ∀ ε : ℝ, 0 ≤ ε → Approx G H (hops n p) ε := by
  obtain ⟨H,hc',sol⟩ := theorem3 G hg n p hn hp hc
  refine ⟨H,hc',fun ε hε => ⟨sol.1,?_⟩⟩
  intro u v w hw
  obtain ⟨l,pl,hl⟩ := sol.2 u v w hw
  obtain ⟨q,pq⟩ := hw.1
  exact ⟨w,l,pl,hl,by linarith [mul_nonneg hε (nonneg hg pq)]⟩

theorem theorem1 (E : V → V → Prop)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hc : Fintype.card V = n) :
    ∃ H : Finset (V × V), H.card ≤ p ∧ Shortcut E H (hops n p) := by
  obtain ⟨H,hc',sol⟩ := theorem3 (Free E) (fun _ _ _ e => e.2.ge) n p hn hp hc
  refine ⟨H,hc',?_,?_⟩
  · intro e he
    obtain ⟨w,⟨l,pl⟩,_⟩ := sol.1 e he
    exact ⟨l.length,forget (fun e => e.1) pl⟩
  intro u v h
  obtain ⟨m,hm⟩ := h
  obtain ⟨l,pl,hl⟩ := sol.2 u v 0 (free_min hm)
  exact ⟨l.length,hl,forget (fun e => e.imp (fun x => x.1) (fun x => x.1)) pl⟩

end BH.Sample
#print axioms BH.Sample.theorem3_approx
#print axioms BH.Sample.theorem1
