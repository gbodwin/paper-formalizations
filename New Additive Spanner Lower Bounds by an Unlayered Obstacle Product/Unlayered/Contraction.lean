import Unlayered.ProductGap
namespace Unlayered.Product.Config
open Grid SimpleGraph
variable (C : Config) (H : SimpleGraph C.Node) (a : C.Demand)

/-- A walk on the ports and ordinary inner vertices with budget n.
Only the inner edges are required to survive in H. Allowing all connectors
enlarges the set of possible competitors, which is safe for lower bounds. -/
inductive Travel : C.O → C.I → ℕ → Prop where
  | start : Travel (C.loc a 0) (C.input a) 0
  | inner {o : C.O} {s t : C.I} {n : ℕ} (p : Travel o s n)
      (e : C.innerGraph.Adj s t) (h : H.Adj (C.inside o s) (C.inside o t)) :
      Travel o t (n+1)
  | forward (b : C.Demand) (i : ℕ) (hi : i < len C.ho b) {n : ℕ}
      (p : Travel (C.loc b i) (C.output b) n) :
      Travel (C.loc b (i+1)) (C.input b) (n+(C.m+1))
  | backward (b : C.Demand) (i : ℕ) (hi : i < len C.ho b) {n : ℕ}
      (p : Travel (C.loc b (i+1)) (C.input b) n) :
      Travel (C.loc b i) (C.output b) (n+(C.m+1))
  | relax {o : C.O} {s : C.I} {m n : ℕ} (p : Travel o s m) (h : m ≤ n) :
      Travel o s n

def AtSlot (b : C.Demand) (i j n : ℕ) :=
  (∃ t, C.Travel H a (C.loc b i) (C.output b) t ∧ t+j ≤ n) ∨
  (∃ t, C.Travel H a (C.loc b (i+1)) (C.input b) t ∧ t+(C.m+1-j) ≤ n)

def Lift : C.Node → ℕ → Prop
  | .inl (o,s), n => C.Travel H a o s n
  | .inr ((o,d),j), n => ∃ b : C.Demand, ∃ i < len C.ho b,
      C.loc b i = o ∧ b.2 = d ∧ C.AtSlot H a b i (j.val+1) n

theorem slot_iff (b : C.Demand) (i : ℕ) (hi : i < len C.ho b) (j n : ℕ) (hj : j ≤ C.m+1) :
    C.Lift H a (C.slot b i j) n ↔ C.AtSlot H a b i j n := by
  cases j with
  | zero =>
    change C.Travel H a (C.loc b i) (C.output b) n ↔ _
    constructor
    · exact fun h => .inl ⟨n,h,le_rfl⟩
    · rintro (⟨t,p,h⟩|⟨t,p,h⟩)
      · exact .relax p h
      · exact .relax (.backward b i hi p) h
  | succ j =>
    by_cases hm : j < C.m
    · rw [slot,dite_eq_left hm,Lift]
      constructor
      · rintro ⟨d,k,hk,hc,hd,h⟩
        obtain ⟨rfl,rfl⟩ := C.recover hk hi hc (congrArg C.plug hd)
        exact h
      · exact fun h => ⟨b,i,hi,rfl,rfl,h⟩
    · have he : j = C.m := by omega
      subst j
      rw [slot,dite_eq_right (lt_irrefl _)]
      change C.Travel H a (C.loc b (i+1)) (C.input b) n ↔ _
      constructor
      · exact fun h => .inr ⟨n,h,by omega⟩
      · rintro (⟨t,p,h⟩|⟨t,p,h⟩)
        · exact .relax (.forward b i hi p) h
        · exact .relax p (by omega)

theorem across (b : C.Demand) (i : ℕ) (hi : i < len C.ho b) {j k n : ℕ}
    (hj : j ≤ C.m+1) (hk : k ≤ C.m+1) (hd : j ≤ k+1) (hd' : k ≤ j+1)
    (h : C.Lift H a (C.slot b i j) n) : C.Lift H a (C.slot b i k) (n+1) := by
  rw [C.slot_iff H a b i hi j n hj] at h
  rw [C.slot_iff H a b i hi k _ hk]
  rcases h with ⟨t,p,ht⟩|⟨t,p,ht⟩
  · exact .inl ⟨t,p,by omega⟩
  · exact .inr ⟨t,p,by omega⟩

theorem step_lift (hH : H ≤ C.product) {s t : C.Node} (e : H.Adj s t) {n : ℕ}
    (h : C.Lift H a s n) : C.Lift H a t (n+1) := by
  rcases ((fromRel_adj C.Rel _ _).mp (hH e)).2 with
    ⟨b,i,hi,(⟨j,hj,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩)⟩ | ⟨b,i,hi,(⟨j,hj,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩)⟩
  · exact Travel.inner h (step_adj C.hi (C.label b) hj) e
  · exact C.across H a b i hi (by omega) (by omega) (by omega) le_rfl h
  · exact Travel.inner h (step_adj C.hi (C.label b) hj).symm e
  · exact C.across H a b i hi (by omega) (by omega) le_rfl (by omega) h

theorem lift_walk (hH : H ≤ C.product) {s t : C.Node} (p : H.Walk s t)
    (n : ℕ) (h : C.Lift H a s n) : C.Lift H a t (n+p.length) := by
  induction p generalizing n with
  | nil => exact h
  | cons e p ih =>
    rw [Walk.length_cons, ← add_assoc,add_right_comm]
    exact ih _ (C.step_lift H a hH e h)

theorem contract (hH : H ≤ C.product) (p : H.Walk (C.pair a).1 (C.pair a).2) :
    C.Travel H a (C.loc a (len C.ho a)) (C.input a) p.length := by
  have h := C.lift_walk H a hH p 0 (@Travel.start C H a)
  rw [zero_add] at h
  exact h

end Unlayered.Product.Config
