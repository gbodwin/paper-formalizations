import ReachabilityPreservers.Growth
namespace ReachabilityPreservers.Run
variable {I A : Type*} [DecidableEq I] {K : List I} {b : ℕ}
    {S : List (Row I A)} {r : Row I A} {i : I}

def back (b) := inc (inc (inc (inc (inc b))))
def space (b : ℕ) : ℕ → ℕ
  | 0 => inc b
  | k+1 => back (space (grow b) k)

theorem space_eq (b n : ℕ) : space b n + 1 = (b+1)*2^(7*n+1) := by
  induction n generalizing b with
  | zero => simp [space,inc];ring
  | succ n ih =>
    have k (x : ℕ) : back x + 1 = (x+1)*32 := by unfold back inc;ring
    rw [space,k,ih,show 7*(n+1)+1 = 7*n+1+7 by omega,pow_add]
    unfold grow inc
    ring

theorem le_space (b n) : b ≤ space b n := by
  have h : 1 ≤ 2^(7*n+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have k := Nat.mul_le_mul_left (b+1) h
  rw [Nat.mul_one,← space_eq] at k
  omega

structure Safe (K : List I) (b c : ℕ) (v : Result I A) : Prop where
  t : Width c v.t
  log : ∀ f, (∀ a, Width 0 (f a)) → Width c (v.z f)
  eval : ∀ r : Row I A, Fit K b r → FM.Aff r.b → Width c (r.b v.x)

theorem last_safe (h : ∀ u ∈ S, Fit [] b u) : Safe [] b (inc b) (endPoint S) := by
  unfold endPoint
  cases e : best threshold (S.filter (fun r => decide (0 < r.t))) with
  | none =>
    exact ⟨(Width.one _).neg,fun _ _ => Width.zero _,fun _ m _ => m.c.advance⟩
  | some r =>
    have u := h r (List.mem_filter.mp (maximum e).1).1
    exact ⟨u.c.neg.div u.t,fun f w => u.t.inv.mul (u.log f w),fun _ m _ => m.c.advance⟩

theorem restored {c : ℕ} {v : Result I A} (l : b ≤ c)
    (s : Safe K (grow b) c v)
    (h : ∀ u ∈ S, Fit (i::K) b u) (a : ∀ u ∈ S, FM.Aff u.b) :
    Width (inc (inc (inc c))) (restore i S v.t v.x) := by
  have k (r) (m : r ∈ S) : Width (inc (inc (inc c))) (limit i v.t v.x r) := by
    have g := h r m
    have q := ((g.t.mono l).mul s.t).add (s.eval r g.weaken (a r m)).advance
    exact q.neg.div ((g.axes i List.mem_cons_self).mono l).advance.advance
  unfold restore
  cases e : best (limit i v.t v.x) (pos i S) with
  | some r => exact k r (positive.mp (maximum e).1).1
  | none =>
    cases f : best (fun r => -limit i v.t v.x r) (neg i S) with
    | some r => exact k r (negative.mp (maximum f).1).1
    | none => exact Width.zero _

theorem safe {P : Problem I A} (h : ∀ u ∈ S, Fit K b u) (g : ∀ u ∈ S, P.Sound K u) :
    Safe K b (space b K.length) (descend K S) := by
  induction K generalizing b S with
  | nil => exact last_safe h
  | cons i K ih =>
    have y := ih (next_fit h) (Problem.reduce g)
    have l := (le_grow b).trans (le_space (grow b) K.length)
    have u := restored l y h (fun r m => (g r m).aff)
    rw [descend,List.length_cons,space]
    refine ⟨y.t.advance.advance.advance.advance.advance,fun f w =>
      (y.log f w).advance.advance.advance.advance.advance,?_⟩
    intro r m e
    dsimp only
    rw [line e]
    have z := ((m.axes i List.mem_cons_self).mono l).advance.advance.advance
    exact (y.eval r m.weaken e).advance.advance.advance.advance.add (z.mul u)

theorem sizes (P : Problem I A) (h : P.Ready) :
    let d := space (inputWidth P) P.keys.length
    Width d P.solve.t ∧ (∀ i, Width d (P.solve.x i)) ∧
      ∀ f, (∀ a, Width 0 (f a)) → Width d (P.solve.z f) := by
  have k := safe (fits P) (Problem.initial h)
  refine ⟨k.t,?_,k.log⟩
  intro i
  let r : Row I A := ⟨0,fun x => x i,fun _ => 0⟩
  apply k.eval r _ (FM.coord i)
  refine ⟨Width.zero _,Width.zero _,?_,fun _ _ => Width.zero _⟩
  intro j _
  by_cases e : i = j
  · simpa [r,slope,move,e] using Width.one (inputWidth P)
  simpa [r,slope,move,e] using Width.zero (inputWidth P)
end ReachabilityPreservers.Run
