import TokenProof.Run
open Finset Amplification Amplification.Product
open scoped Classical
namespace TokenProof
noncomputable section
variable {V R : Type} {T : Finset V} {a h k : ℕ}

abbrev Cell (R : Type) (T : Finset V) (i : Fin k) := R × Context T i
def put (f : R → T) (i : Fin k) (e : Cell R T i) (j : Fin k) : T :=
  if ne : j ≠ i then e.2 ⟨j,ne⟩ else f e.1
abbrev UnitToken (T : Finset V) (a h k : ℕ) :=
  (Fin k → T) × Fin (load h k*a)

variable [Fintype R]

lemma degrees (f : R → T) (i : Fin k) (u : Fin k → T) :
    (fib (put f i) u).card = (fib f (u i)).card := by
  apply card_bij (fun e _ => e.1)
  · intro e he
    have d := congrFun (mem.mp he) i
    exact mem.mpr (by simpa [put] using d)
  · intro e he e' he' eq
    refine Prod.ext eq ?_
    funext j
    have d := congrFun ((mem.mp he).trans (mem.mp he').symm) j.val
    simpa [put,j.property] using d
  · intro x hx
    refine ⟨(x,fun j => u j.val),mem.mpr ?_,rfl⟩
    funext j
    by_cases hj : j = i
    · subst j; simpa [put] using mem.mp hx
    simp [put,hj]

abbrev Plan (f g : R → T) (a h k : ℕ) :=
  Trace a h (Prod.fst : UnitToken T a h k → Fin k → T) (put f) (put g)

theorem plans {f g : R → T} (ap : 0 < a) (hp : 0 < h)
    (le : regular a h f) (ri : regular a h g) (k : ℕ) :
    Nonempty (Plan f g a h k) := by
  apply run hp ap
  · intro i u; rw [degrees]; exact le _
  · intro i u; rw [degrees]; exact ri _
  intro u
  symm
  apply Eq.trans (show load h k*a = (univ : Finset (Fin (load h k*a))).card by simp)
  refine card_bij (s := (univ : Finset (Fin (load h k*a)))) (t := fib (Prod.fst : UnitToken T a h k → _) u) (fun j _ => (u,j)) ?_ ?_ ?_
  · intro j _; exact mem.mpr rfl
  · intro _ _ _ _ eq; exact congrArg Prod.snd eq
  · rintro ⟨x,y⟩ hy
    exact ⟨y,mem_univ _,Prod.ext (mem.mp hy).symm rfl⟩

variable {f g : R → T} (P : Plan f g a h k) (z : UnitToken T a h k)
def terminal := P.state k z
def record (i : Fin k) := (P.move i z).1

omit [Fintype R] in
lemma stable (j : Fin k) (m n : ℕ) (mn : m ≤ n) (nk : n ≤ k)
    (outside : j.val < m ∨ n ≤ j.val) :
    P.state m z j = P.state n z j := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ n mn ih =>
    let i : Fin k := ⟨n,nk⟩
    have h : j ≠ i := by intro eq; subst j; unfold i at *; simp at outside; omega
    refine (ih (by omega) (by omega)).trans ?_
    change P.state i.val z j = P.state (i.val+1) z j
    rw [← P.before i,← P.after i]
    simp [put,h]

omit [Fintype R] in
lemma links (i : Fin k) :
    f (record P z i) = z.1 i ∧ g (record P z i) = terminal P z i ∧
      (P.move i z).2 = context z.1 (terminal P z) i := by
  have l (j : Fin k) := congrFun (congrFun (P.before i) z) j
  have r (j : Fin k) := congrFun (congrFun (P.after i) z) j
  have init := stable P z i 0 i.val (by omega) i.isLt.le (Or.inr le_rfl)
  rw [P.start] at init
  refine ⟨?_,?_,?_⟩
  · simpa [put,record] using (l i).trans init.symm
  · have stop := stable P z i (i.val+1) k i.isLt le_rfl (Or.inl (by omega))
    simpa [put,record,terminal] using (r i).trans stop
  funext j
  by_cases h : j.val < i
  · have stop := stable P z j.val i.val k i.isLt.le le_rfl (Or.inl h)
    simpa [put,context,h,j.property,terminal] using (l j.val).trans stop
  · have start := stable P z j.val 0 i.val (by omega) i.isLt.le (Or.inr (le_of_not_gt h))
    rw [P.start] at start
    simpa [put,context,h,j.property] using (l j.val).trans start.symm
end
end TokenProof
