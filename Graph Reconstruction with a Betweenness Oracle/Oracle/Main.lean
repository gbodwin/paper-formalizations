import Oracle.Spanning
import Oracle.Cluster

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r a v : V} {D : ℕ} {T : V → V → Prop}

theorem Spanning.level {v : V} (t : Spanning G r X T) (u : Spanning H r X T)
    (hv : v ∈ X) : G.dist r v = H.dist r v := by
  by_cases n : v = r
  · simp [n]
  obtain ⟨a,e,_⟩ := t.total hv n
  have l := (t.arc e).2.2.2
  have h := (u.arc e).2.2.2
  have := Spanning.level t u (t.arc e).1
  omega
termination_by G.dist r v
decreasing_by omega

theorem Spanning.transfer {v : V} (t : Spanning G r X T) (u : Spanning H r X T)
    (S : Star G r X) (R : Star H r X) (geo : Geodetic G) (hv : v ∈ X)
    (b : Bet G r a v) : Bet H r a v := by
  by_cases e : a = v
  · subst a; exact Bet.last (R.reach hv)
  have l := b.strict e
  have n : v ≠ r := by rintro rfl; simp at l
  obtain ⟨p,h,_⟩ := t.total hv n
  obtain ⟨hp,_,ed,eq⟩ := t.arc h
  obtain ⟨_,_,ed',eq'⟩ := u.arc h
  have c := along geo b (((upward S hp (by omega : G.dist r p < G.dist r v)).mp ed).1) (by omega)
  have ih := Spanning.transfer t u S R geo hp c
  exact (ih.join (((upward R hp (by omega : H.dist r p < H.dist r v)).mp ed').1)).1
termination_by G.dist r v
decreasing_by omega

def completion (D n : ℕ) := n * (2+3*D*(Nat.log 2 n+2)) * (3*D*(Nat.log 2 n+2))

theorem geodetic_local (hd : 0 < D) (i : ℕ) (r : V) (X : Finset V) :
    Solves (fun G => (Star G r X ∧ Bound G D) ∧ Geodetic G)
      (fun G f => f = induced X G)
      (completion D X.card + work i D (depth D X.card) (mass X))
      (risk i (depth D X.card) (mass X)) := by
  rw [← zero_add (risk _ _ _)]
  apply ((lemma16 hd i r X).restrict (fun _ h => h.1)).next le_rfl
  rintro T ⟨G,⟨⟨S,bd⟩,geo⟩,t⟩
  have f := finish S bd hd _ _ le_rfl (rank_upper (n := X.card) (by omega : 0 < 3*D)).le
  refine Learns.solve (f := induced X) ?_ (fun _ _ => rfl)
  apply f.restrict
  rintro H ⟨⟨⟨R,_⟩,gh⟩,u⟩
  exact ⟨⟨S,R,fun _ _ _ hv => ⟨t.transfer u S R geo hv,u.transfer t R S gh hv⟩⟩,gh⟩

variable [Fintype V]
theorem fullStar (c : G.Connected) (r : V) : Star G r univ :=
  ⟨mem_univ _,fun _ => c _ _,fun _ _ => mem_univ _⟩

def cost16 (i D n : ℕ) := work i D (depth D n) (n-1)
def failure (i D n : ℕ) := risk i (depth D n) (n-1)

/-- Theorem 28. No initial tree or path data. All exponents and the failure
probability are explicit. -/
theorem theorem28 (V : Type) [Fintype V] (hd : 0 < D) (i : ℕ) :
    Solves (fun G : SimpleGraph V => G.Connected ∧ Bound G D ∧ Geodetic G)
      (fun G f => f = G.Adj)
      (completion D (Fintype.card V) + cost16 i D (Fintype.card V))
      (failure i D (Fintype.card V)) := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨.ret (fun _ _ => False),fun _ p => (h.false (Classical.choice p.1.nonempty)).elim⟩
  | inr h =>
    have q := geodetic_local hd i (Classical.choice h) (univ : Finset V)
    unfold mass at q
    rw [card_univ] at q
    apply (q.restrict (fun _ p => ⟨⟨fullStar p.1 _,p.2.1⟩,p.2.2⟩)).post id
    rintro G _ f rfl
    funext u v; simp [induced]

theorem distances (hd : 0 < D) (i : ℕ) (r : V) :
    Solves (fun G : SimpleGraph V => G.Connected ∧ Bound G D)
      (fun G f => f = G.dist r) (cost16 i D (Fintype.card V)) (failure i D (Fintype.card V)) := by
  have q := lemma16 hd i r (univ : Finset V)
  unfold mass at q
  rw [card_univ] at q
  let f (t : V → V → Prop) := if h : ∃ G, Spanning G r univ t then h.choose.dist r else fun _ => 0
  apply (q.restrict (fun _ p => ⟨fullStar p.1 _,p.2⟩)).post f
  intro G _ t h
  have e : ∃ H, Spanning H r univ t := ⟨G,h⟩
  simp only [f,dite_eq_left e]
  exact funext fun v => e.choose_spec.level h (mem_univ v)

end
end Oracle
