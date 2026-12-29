import Spanning.GuardRead

/-! Average over a single block after fixing every other coordinate.
No promise of independence among the success events is used. -/
namespace Spanning.Lower.Guard
open Finset Exposure
variable {n b p q K d : ℕ} {E R : Type} [Fintype E] [DecidableEq E] [DecidableEq R]

abbrev Boards (n b : ℕ) := Fin b → Input n

def eligible (g : Slots n E) (S : Input n → Finset E → Prop) (d : ℕ)
    (I : Input n) (Q : ReaderTree n q) :=
  certified (S I) d (answers g I Q)

omit [DecidableEq E] in
theorem context_bound {J : Type} (U : Finset J) (showI : J → Input n) (live : U.Nonempty) (j : Fin b)
    (g : Slots n E) (S : Input n → Finset E → Prop) (d : ℕ)
    (hard : ∀ Q : ReaderTree n q, U.card < 4*∑ I ∈ U, errorBit (eligible g S d (showI I) Q))
    (F : (Fin b → J) → ReaderTree n q)
    (fixed : ∀ x I, F (Function.update x j I) = F x) :
    (boards U b).card <
      4*∑ x ∈ boards U b, errorBit (eligible g S d (showI (x j)) (F x)) := by
  let f := fun x : (Fin b → J) => errorBit (eligible g S d (showI (x j)) (F x))
  have e (x : (Fin b → J)) : U.card < 4*∑ I ∈ U, f (Function.update x j I) := by
    simp only [f,fixed,Function.update_self]
    exact hard (F x)
  have h := sum_lt_sum_of_nonempty (boards_live live b) (fun x _ => e x)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,resample,
    mul_comm (boards U b).card,mul_left_comm 4] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- A precise single-block hypothesis at the printed 2/3 threshold is
enough, since the reduction produces success at least 3/4. This theorem
derives a fixed local decoder rather than assuming block density. -/
theorem transfer {J : Type} (U : Finset J) (showI : J → Input n) (live : U.Nonempty) (bp : 0 < b)
    (g : Slots n E) (S : Input n → Finset E → Prop)
    (mono : ∀ I ∈ U, ∀ u v, u ⊆ v → S (showI I) u → S (showI I) v)
    (C : Finset R) (cp : C.Nonempty) (G : (Fin b → J) → Finset R)
    (F : (Fin b → J) → R → Fin b → ReaderTree n q)
    (fixed : ∀ x j I i, F (Function.update x j I) i j = F x i j)
    (X : (Fin b → J) → R → Finset (Fin b))
    (sub : ∀ x ∈ boards U b, G x ⊆ C)
    (D : (Fin b → J) → ℕ)
    (ok : ∀ x ∈ boards U b, 2*C.card ≤ 3*((G x).card+D x))
    (rare : 96*(∑ x ∈ boards U b, D x) ≤ (boards U b).card*C.card)
    (span : ∀ x ∈ boards U b, ∀ i ∈ G x, ∀ j ∉ X x i,
      S (showI (x j)) (answers g (showI (x j)) (F x i j)))
    (small : ∀ x ∈ boards U b, ∀ i ∈ G x,
      ∑ j, (answers g (showI (x j)) (F x i j)).card ≤ K)
    (few : ∀ x ∈ boards U b, ∀ i ∈ G x, (X x i).card ≤ p)
    (mp : 0 < Fintype.card E) (dp : 0 < d)
    (budget : 32*(p*Fintype.card E+d*5*K) ≤ b*Fintype.card E) :
    ∃ Q : ReaderTree n (probes q d),
      4*(∑ I ∈ U, errorBit (eligible g S d (showI I) Q)) ≤ U.card := by
  classical
  by_contra! hard
  let B := boards U b
  let W := Fin (d*5) → E
  let A := fun (x : (Fin b → J)) i j => answers g (showI (x j)) (F x i j)
  let cost := fun (x : (Fin b → J)) (i r : R) (j : Fin b) (w : W) =>
    errorBit (certified (S (showI (x j))) d (screen (A x i j) w ∪ screen (A x r j) w))
  have one (i r : R) (j : Fin b) (w : W) :
      B.card < 4*∑ x ∈ B, cost x i r j w := by
    have a := context_bound U showI live j g S d hard
      (fun x => double (prune g (F x i j) w) (prune g (F x r j) w))
      (by intro x I; rw [fixed,fixed])
    simpa only [B,cost,A,eligible,probes,double_spec,prune_spec] using a
  have e : (univ : Finset W).card = M E (d*5) := by
    have h := tapes_card (univ : Finset E) (d*5)
    have t : tapes (univ : Finset E) (d*5) = univ := by
      ext w; simp [tapes]
    rw [t,card_univ (α := E)] at h
    exact h
  have wp : (univ : Finset W).Nonempty := card_pos.mp (by rw [e]; exact Nat.pow_pos mp)
  have jp : (univ : Finset (Fin b)).Nonempty := card_pos.mp (by simpa using bp)
  have lower := sum_lt_sum_of_nonempty cp (fun i _ =>
    sum_lt_sum_of_nonempty cp (fun r _ =>
    sum_lt_sum_of_nonempty jp (fun j _ =>
    sum_lt_sum_of_nonempty wp (fun w _ => one i r j w))))
  have upper (x : (Fin b → J)) (hx : x ∈ B) :
      72*(∑ i ∈ C, ∑ r ∈ C, ∑ j, ∑ w, cost x i r j w) ≤
        (17*C.card*C.card+96*C.card*D x)*(b*M E (d*5)) :=
    average_errors C (G x) (sub x hx) (D x) (ok x hx) (A x) (X x) (fun j => S (showI (x j)))
      (fun j => mono (x j) (Fintype.mem_piFinset.mp hx j)) (span x hx)
      mp dp (small x hx) (few x hx) budget
  have h := sum_le_sum (s := B) upper
  have swap : (∑ x ∈ B, ∑ i ∈ C, ∑ r ∈ C, ∑ j, ∑ w, cost x i r j w) =
      ∑ i ∈ C, ∑ r ∈ C, ∑ j, ∑ w, ∑ x ∈ B, cost x i r j w := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_comm
  rw [← mul_sum,swap,← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,e,card_univ,Fintype.card_fin,← mul_sum] at lower
  change 96*(∑ x ∈ B, D x) ≤ B.card*C.card at rare
  linarith only [h,lower,Nat.mul_le_mul_right (C.card*b*M E (d*5)) rare]

end Spanning.Lower.Guard
