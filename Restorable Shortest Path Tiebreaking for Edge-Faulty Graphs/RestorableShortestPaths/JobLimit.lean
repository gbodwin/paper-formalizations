import RestorableShortestPaths.PrivateClock

/-!
# A limitation when the number of jobs has no bound in terms of n

Independent reviewer proof adopted from SHA-256
b6ee1e51d3b64797ecb6b2d9b420d063f9aae0f4b32e9e326cf6e875b70da72d.

On a star, the center has one active private input among m jobs. Each
job has one round. Across all jobs only one flag is sent. The output
vector at one leaf has to identify the active job. Every finite packet
protocol with a fixed number of slots, even with public randomness,
can distinguish only as many possibilities per tape as transcripts.
-/
namespace RestorableShortestPaths.Schedule.JobLimit

open Padding.Flood
variable {n m r c : Nat} {u v : Fin n}

def star (u : Fin n) : Graph (Fin n) where
  adj x y := x ≠ y ∧ (x=u ∨ y=u)
  symm := fun h => ⟨Ne.symm h.1,h.2.symm⟩
  loopless := fun h => h.1 rfl

def spokes (u : Fin n) : Ports n :=
  fun y => if y = u then Finset.univ.erase u else {u}

theorem ports (u x y : Fin n) : y ∈ spokes u x ↔ (star u).adj x y := by
  by_cases h : x = u
  · subst x
    simp [spokes,star,ne_comm]
  · simp [spokes,star,h]
    exact fun he => he.symm ▸ h

def flag (u v : Fin n) (i : Fin m) : BlackBox.Program n m Bool (Fin 1) where
  start j x := decide (j=i ∧ x=u)
  send _ _ _ y s := if s ∧ y=v then some 0 else none
  update _ _ _ _ inbox := (inbox u).isSome

def answer (u v : Fin n) (i j : Fin m) : Bool :=
  BlackBox.alone (flag u v i) (spokes u) j 1 v

theorem answer_eq (h : u ≠ v) (i j : Fin m) : answer u v i j = decide (j=i) := by
  by_cases he : j=i <;> simp [answer,BlackBox.alone,flag,spokes,Ne.symm h,he]

theorem inject (h : u ≠ v) : Function.Injective (answer (m := m) u v) := by
  intro i j he
  have := congrFun he i
  simpa [answer_eq h] using this

theorem load (u v : Fin n) (i : Fin m) (x y : Fin n) :
    (∑ j, (Private.trace (flag u v i) (spokes u) 1 x y j).card) ≤ 1 := by
  rw [Finset.sum_eq_single i]
  · simpa using Finset.card_le_univ (Private.trace (flag u v i) (spokes u) 1 x y i)
  · intro j _ hj
    simp [Private.trace,flag,BlackBox.alone,hj]
  · simp

theorem only_private (u v : Fin n) (i j : Fin m) :
    (flag u v i).send = (flag u v j).send ∧
    (flag u v i).update = (flag u v j).update ∧
    ∀ x, x ≠ u → ∀ k, (flag u v i).start k x = (flag u v j).start k x := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx k
  simp [flag,hx]

theorem load_exact (u v : Fin n) (i : Fin m) (x y : Fin n) :
    (∑ j, (Private.trace (flag u v i) (spokes u) 1 x y j).card) =
      if x=u ∧ y=v then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases hx : x=u <;> by_cases hy : y=v <;>
      simp [Private.trace,flag,BlackBox.alone,hx,hy]
  · intro j _ hj
    simp [Private.trace,flag,BlackBox.alone,hj]
  · simp

/-- Allow the entire random tape at every processor. A node may also know
the active input i initially, except at the designated receiving leaf. -/
structure Protocol (n m : Nat) (S M Ω : Type*) where
  initial : Ω → Fin m → Fin n → S
  send : Ω → Nat → Fin n → Fin n → S → M
  step : Ω → Nat → Fin n → S → (Fin n → Option M) → S
  read : Ω → S → Fin m → Bool

variable {S M Ω : Type*} (A : Protocol n m S M Ω)

def run (u : Fin n) (i : Fin m) (ω : Ω) : Nat → Fin n → S
  | 0 => A.initial ω i
  | t+1 =>
    let st := run u i ω t
    fun x => A.step ω t x (st x) (fun y =>
      if y ∈ spokes u x then some (A.send ω t y x (st y)) else none)

def transcript (u v : Fin n) (r : Nat) (ω : Ω) (i : Fin m) : Fin r → M :=
  fun t => A.send ω t.val u v (run A u i ω t.val u)

theorem received (h : u ≠ v) (hinit : ∀ ω i j, A.initial ω i v = A.initial ω j v)
    {ω : Ω} {i j : Fin m} (he : transcript A u v r ω i = transcript A u v r ω j) :
    run A u i ω r v = run A u j ω r v := by
  induction r with
  | zero => exact hinit _ _ _
  | succ r ih =>
    have hpre : transcript A u v r ω i = transcript A u v r ω j :=
      funext fun t => congrFun he ⟨t.val,Nat.lt_succ_of_lt t.isLt⟩
    simp only [run]
    apply congrArg₂ (A.step ω r v) (ih hpre)
    funext z
    by_cases hz : z=u
    · subst z
      have hh : A.send ω r u v (run A u i ω r u) = A.send ω r u v (run A u j ω r u) :=
        congrFun he ⟨r,Nat.lt_succ_self _⟩
      simp only [hh]
    · simp [spokes,Ne.symm h,hz]

def correct (u v : Fin n) (r : Nat) (i : Fin m) (ω : Ω) : Prop :=
  A.read ω (run A u i ω r v) = answer u v i

theorem fixed [Fintype M] (h : u ≠ v) (hinit : ∀ ω i j, A.initial ω i v = A.initial ω j v)
    (ω : Ω) (I : Finset (Fin m)) (hi : ∀ i ∈ I, correct A u v r i ω) :
    I.card ≤ Fintype.card M^r := by
  classical
  have ht : Set.InjOn (transcript A u v r ω) ↑I := by
    intro i ii j ij he
    apply inject h
    calc
      _ = A.read ω (run A u i ω r v) := (hi i ii).symm
      _ = _ := congrArg (A.read ω) (received A h hinit he)
      _ = _ := hi j ij
  rw [← Finset.card_image_of_injOn ht]
  simpa using Finset.card_le_univ (I.image (transcript A u v r ω))

variable [Fintype M] [Fintype Ω] [Nonempty Ω]

/-- Failure probability at most n^(-c) for each hidden input i, with
the same quantifier order as the finite scheduling guarantee. -/
def Reliable (u v : Fin n) (r c : Nat) : Prop :=
  ∀ i, ∃ bad : Finset Ω, bad.card*n^c ≤ Fintype.card Ω ∧
    ∀ ω ∉ bad, correct A u v r i ω

theorem workload_bound (h : u ≠ v) (hinit : ∀ ω i j, A.initial ω i v = A.initial ω j v)
    (hn : 2 ≤ n^c) (hs : Reliable A u v r c) : m ≤ 2 * Fintype.card M^r := by
  classical
  have hlow (i : Fin m) : Fintype.card Ω ≤ 2 * ∑ ω, if correct A u v r i ω then 1 else 0 := by
    obtain ⟨bad,hbad,hgood⟩ := hs i
    have hb := (Nat.mul_le_mul_left bad.card hn).trans hbad
    have ht : Finset.univ \ bad ⊆ Finset.univ.filter (fun ω => correct A u v r i ω) := by
      intro ω hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood _ (Finset.mem_sdiff.mp hω).2⟩
    have hi := Finset.card_le_card ht
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hi
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  have hupp (ω : Ω) : (∑ i, if correct A u v r i ω then 1 else 0) ≤ Fintype.card M^r := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact fixed A h hinit ω _ (fun i hi => (Finset.mem_filter.mp hi).2)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Ω))
  calc
    m * Fintype.card Ω = ∑ _ : Fin m, Fintype.card Ω := by simp
    _ ≤ ∑ i, 2 * ∑ ω, if correct A u v r i ω then 1 else 0 :=
      Finset.sum_le_sum (fun i _ => hlow i)
    _ = 2 * ∑ ω, ∑ i, if correct A u v r i ω then 1 else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _ : Ω, Fintype.card M^r := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun ω _ => hupp ω))
    _ = _ := by simp [Nat.mul_comm,Nat.mul_assoc]

/-- Even allowing all tapes at each receiver, the exact uniform slot cap
and packet alphabet bound preclude arbitrarily many one-round jobs. -/
theorem unbounded_jobs {bits : Nat} (h : u ≠ v) (hinit : ∀ ω i j, A.initial ω i v = A.initial ω j v)
    (hn : 2 ≤ n^c) (hb : Fintype.card M ≤ 2^bits) (hm : 2*2^(bits*r) < m) :
    ¬ Reliable A u v r c := by
  intro hs
  apply (Nat.not_le.mpr hm)
  apply (workload_bound A h hinit hn hs).trans
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

end RestorableShortestPaths.Schedule.JobLimit

