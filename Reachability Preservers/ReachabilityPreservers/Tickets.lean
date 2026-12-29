import ReachabilityPreservers.Cuts
namespace ReachabilityPreservers.Thin
open Finset
variable {V : Type*} [DecidableEq V] {G C : Graph V} {j L n : ℕ}

abbrev Level (V : Type*) := V × V → ℕ
abbrev Ticket (V : Type*) := (Σ _ : V × V, ℕ) ⊕ ℕ

def weight (w : Level V) (G : Graph V) := ∑ e ∈ G, 2^(w e)

def pool (w : Level V) (G : Graph V) (pad : ℕ) : Finset (Ticket V) :=
  (G.sigma (fun e => range (2^w e))).disjSum (range pad)

omit [DecidableEq V] in
theorem pool_card (w : Level V) (G : Graph V) (pad : ℕ) :
    (pool w G pad).card = weight w G + pad := by
  simp [pool,weight,card_sigma]

def rows (n : ℕ) (T : Finset (Ticket V)) := Fintype.piFinset (fun _ : Fin n => T)

omit [DecidableEq V] in
theorem rows_card (n : ℕ) (T : Finset (Ticket V)) : (rows n T).card = T.card ^ n :=
  Fintype.card_piFinset_const T n

def takeEdge : Ticket V → Graph V
  | .inl t => {t.1}
  | .inr _ => ∅

def draw (x : Fin n → Ticket V) : Graph V := univ.biUnion (fun i => takeEdge (x i))

theorem draw_card (x : Fin n → Ticket V) : (draw x).card ≤ n := by
  unfold draw
  apply card_biUnion_le.trans
  have h (i : Fin n) (_ : i ∈ univ) : (takeEdge (x i)).card ≤ 1 := by
    cases x i <;> simp [takeEdge]
  simpa using sum_le_sum (s := univ) h

theorem draw_subset {w : Level V} {pad : ℕ} {x : Fin n → Ticket V}
    (m : x ∈ rows n (pool w G pad)) : draw x ⊆ G := by
  apply biUnion_subset.mpr
  intro i _
  have h := Fintype.mem_piFinset.mp m i
  rcases mem_disjSum.mp h with ⟨a,t,z⟩|⟨a,_,z⟩
  · rw [← z,takeEdge]
    exact singleton_subset_iff.mpr (mem_sigma.mp t).1
  rw [← z,takeEdge]
  exact empty_subset _

theorem avoid {w : Level V} {pad : ℕ} {x : Fin n → Ticket V}
    (m : x ∈ rows n (pool w G pad)) (z : Miss (draw x) C) :
    x ∈ rows n (pool w (G \ C) pad) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := Fintype.mem_piFinset.mp m i
  rcases mem_disjSum.mp h with ⟨a,t,y⟩|⟨a,t,y⟩
  · obtain ⟨f,b⟩ := mem_sigma.mp t
    have q : a.1 ∈ draw x := mem_biUnion.mpr ⟨i,mem_univ _,by rw [← y,takeEdge]; simp⟩
    exact mem_disjSum.mpr (.inl ⟨a,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨f,z _ q⟩,b⟩,y⟩)
  exact mem_disjSum.mpr (.inr ⟨a,t,y⟩)

/-- Integer form of (1-1/j)^j ≤ 1/2. -/
theorem half_block (j L u : ℕ) (hj : 0 < j) (hu : u+L ≤ j*L) (r : ℕ) :
    2^r * u^(j*r) ≤ (j*L)^(j*r) := by
  cases j with
  | zero => omega
  | succ a =>
    have binom (d : ℕ) : u^(d+1) + (d+1)*L*u^d ≤ (u+L)^(d+1) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ (u+L)]
        apply le_trans _ (Nat.mul_le_mul_right _ ih)
        rw [pow_succ u (d+1),pow_succ u d]
        nlinarith [show 0 ≤ (d+1)*L^2*u^d from Nat.zero_le _]
    have b : 2*u^(a+1) ≤ ((a+1)*L)^(a+1) := by
      apply le_trans _ ((binom a).trans (Nat.pow_le_pow_left hu _))
      rw [pow_succ,two_mul]
      exact Nat.add_le_add_left (by rw [mul_comm (u^a)]; exact Nat.mul_le_mul_right _ (by omega)) _
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left b _

open scoped Classical in
theorem miss_count (w : Level V) (pad j r L : ℕ)
    (sub : C ⊆ G) (expensive : L ≤ weight w C) (hj : 0 < j)
    (mass : weight w G + pad = j*L) :
    let R := rows (j*r) (pool w G pad)
    2^r * (R.filter (fun x => Miss (draw x) C)).card ≤ R.card := by
  have sub' : ((rows (j*r) (pool w G pad)).filter fun x => Miss (draw x) C) ⊆
      rows (j*r) (pool w (G \ C) pad) :=
    fun _ hx => avoid (mem_filter.mp hx).1 (mem_filter.mp hx).2
  apply (Nat.mul_le_mul_left _ (card_le_card sub')).trans
  rw [rows_card,rows_card,pool_card,pool_card,mass]
  apply half_block _ _ _ hj
  have h : weight w (G \ C) + weight w C = weight w G := sum_sdiff sub
  omega
end ReachabilityPreservers.Thin
