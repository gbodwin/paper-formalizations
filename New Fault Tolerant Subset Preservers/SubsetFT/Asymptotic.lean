import SubsetFT.Conditional
namespace SubsetFT.Attach
/-- A different worst parameter can be selected for each n. This avoids
assuming that the asymptotic constants work for all functions σ at once. -/
theorem worst (Q : Nat → Nat → Prop) (inc : ∀ i c d, c ≤ d → Q i c → Q i d)
    (n : Nat) (pn : 0 < n) :
    ∃ i, 0 < i ∧ i ≤ n ∧ ∀ c, Q i c → ∀ j, 0 < j → j ≤ n → Q j c := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨1,by decide,by decide,fun c h j p l => (show 1 = j by omega) ▸ h⟩
    obtain ⟨i,p,l,k⟩ := ih (by omega)
    by_cases e : ∀ c, Q i c → Q (n+1) c
    · refine ⟨i,p,by omega,?_⟩
      intro c h j a b
      by_cases eq : j = n+1
      · exact eq.symm ▸ e c h
      exact k c h j a (by omega)
    obtain ⟨c,h⟩ := Classical.not_forall.mp e
    have good : Q i c := Classical.byContradiction (fun bad => h (fun g => False.elim (bad g)))
    refine ⟨n+1,by omega,by omega,?_⟩
    intro d g j a b
    by_cases eq : j = n+1
    · exact eq.symm ▸ g
    have le : c ≤ d := by
      by_cases small : d ≤ c
      · exact False.elim (h (fun _ => inc _ _ _ small g))
      omega
    exact k d (inc _ _ _ le good) j a (by omega)

def SequenceForm (Q : Nat → Nat → Nat → Prop) :=
  ∀ σ : Nat → Nat, (∀ n, 0 < n → 0 < σ n ∧ σ n ≤ n) →
    ∃ C n₀, ∀ n, n₀ ≤ n → 0 < n → Q n (σ n) C

theorem diagonal (Q : Nat → Nat → Nat → Prop)
    (inc : ∀ n i c d, c ≤ d → Q n i c → Q n i d) (h : SequenceForm Q) :
    ∃ C n₀, ∀ n, n₀ ≤ n → 0 < n → ∀ a, 0 < a → a ≤ n → Q n a C := by
  classical
  let σ := fun n => if p : 0 < n then Classical.choose (worst _ (inc n) n p) else 0
  have hs : ∀ n, 0 < n → 0 < σ n ∧ σ n ≤ n ∧
      ∀ c, Q n (σ n) c → ∀ j, 0 < j → j ≤ n → Q n j c := by
    intro n pn
    simp only [σ,dite_eq_left pn]
    exact Classical.choose_spec (worst _ (inc n) n pn)
  obtain ⟨c,b,k⟩ := h σ (fun n p => ⟨(hs n p).1,(hs n p).2.1⟩)
  exact ⟨c,b,fun n l p => (hs n p).2.2 c (k n l p)⟩

def Instance4 (dir : Bool) (n a C : Nat) :=
  ∃ g m, ∃ F : Box n g, Shape dir F.G ∧ F.S.length ≤ a ∧
    F.T.length^2*(g+1) ≤ n*a ∧ n*a ≤ C*m ∧ F.forces dir m

def Instance36 (n a C : Nat) :=
  ∃ g m, ∃ F : Box n g, Shape false F.G ∧ F.S.length ≤ a ∧
    0 < g ∧ F.T.length^2*g ≤ n*a ∧ n*a ≤ C*m ∧ F.forces false m

theorem paper4 {dir : Bool} (h : SequenceForm (Instance4 dir)) :
    ∃ C n₀, Hyp4 dir C n₀ := by
  apply diagonal (Instance4 dir) _ h
  rintro n a c d l ⟨g,m,F,s,b,t,r,k⟩
  exact ⟨g,m,F,s,b,t,Nat.le_trans r (Nat.mul_le_mul_right m l),k⟩

theorem paper36 (h : SequenceForm Instance36) : ∃ C n₀, Hyp36 C n₀ := by
  apply diagonal Instance36 _ h
  rintro n a c d l ⟨g,m,F,s,b,p,t,r,k⟩
  exact ⟨g,m,F,s,b,p,t,Nat.le_trans r (Nat.mul_le_mul_right m l),k⟩

theorem sequence5and6 {dir : Bool} (h : SequenceForm (Instance4 dir)) :
    ∃ C n₀, Conclusion dir C n₀ := by
  obtain ⟨c,b,k⟩ := paper4 h
  exact ⟨c,b,fromFour k⟩

theorem sequence37 (h : SequenceForm Instance36) :
    ∃ C n₀, Conclusion false C n₀ := by
  obtain ⟨c,b,k⟩ := paper36 h
  exact ⟨c,b,theorem37 k⟩

/-- The +1 convention in 4 is sufficient for the positive denominator in 36. -/
theorem fourTo36 {C n₀ : Nat} (h : Hyp4 false C n₀) : Hyp36 C n₀ := by
  intro n r p a q l
  obtain ⟨g,m,F,s,b,t,d,k⟩ := h n r p a q l
  let F' : Box n (g+1) := ⟨F.G,F.S,F.T,F.d,F.ns,F.nt,F.opt,by
    intro u hu v hv x hx y hy
    have := F.gap _ hu _ hv _ hx _ hy
    omega⟩
  exact ⟨g+1,m,F',s,b,by omega,t,d,k⟩
end SubsetFT.Attach
