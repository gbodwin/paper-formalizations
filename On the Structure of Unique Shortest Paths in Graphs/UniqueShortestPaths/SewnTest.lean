import UniqueShortestPaths.SheetsAux

/-! The auxiliary witness with separated sides, short paths and only
two optimal words per prescribed terminal pair. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Simplify Finset
open scoped Classical Fin.NatCast
universe u v t
variable {J U : Type*} {n : ℕ} [NeZero n] {C G : J → Path U}

/-- Every ordinary edge remembers its unique owner. -/
def Via (C : J → Path U) (r : Path U) :=
  ∀ e ∈ r.sides, ∃ s : Side C, Unordered e (label C s)

structure Isolated (b : Pairing C G) (y : U → Fin n) : Prop where
  unique : ∀ s r : Side C, Unordered (label C s) (label C r) → s = r
  apart : ∀ s : Side C, s.1 ≠ (b.matchSide s).1
  positions : ∀ s r : Side C, s.1 = r.1 → (b.matchSide s).1 = (b.matchSide r).1 → s = r
  positive : ∀ s : Side C, 0 < dist y (label C s).1 (label C s).2
  equal : ∀ j, length y (G j) = length y (C j)
  only : ∀ j r, Via C r → (C j).source = r.source → (C j).target = r.target →
    length y r ≤ length y (C j) → r = C j ∨ r = G j

variable {I V : Type*} {P Q : I → Path V} {m : Pairing P Q} {w : Side P → ℕ}

theorem isolate [Fintype I] {b : Pairing C G} (t : Cover m w n b)
    (hp : ∀ i, (P i).Simple) (hq : ∀ i, (Q i).Simple)
    (hb : ∀ d, w d + w d < n) (ht : ∀ i, (∑ j, w ⟨i,j⟩) + (∑ j, w ⟨i,j⟩) < n)
    (h : Clean (spine P) (partner m)) (ha : Branch (spine P))
    (he : Equal m w) (hx : Exact (spine P) (partner m) w) (pos : ∀ d, 0 < w d) :
    Isolated b t.y := by
  refine ⟨fun _ _ => t.unique (replace_charge h ha hx) pos hb,t.apart h,
    fun _ _ => t.positions h hp,?_,fun k => (t.value hb he k).2,?_⟩
  · intro s
    have hs : t.go (t.key s).1 (label C s).1 (label C s).2 := ⟨s,rfl,rfl⟩
    rw [(advance _ (t.inc hs) (hb _)).2]
    exact pos _
  intro k r hr
  apply t.either hp hq hb ht he hx pos k
  intro e h'
  obtain ⟨s,h₁|h₂⟩ := hr e h'
  · exact .inl ⟨_,s,rfl,h₁.symm⟩
  exact .inr ⟨_,s,rfl,by rw [h₂]; rfl⟩

theorem amount_eq [Fintype I] (w : Side P → ℕ) (i : I) :
    amount (spine P) w i = ∑ j, w ⟨i,j⟩ := by
  rw [amount,Fintype.sum_sigma,sum_eq_single i]
  · simp [spine]
  · intro k _ h; simp [spine,h]
  simp

theorem equal_of_balanced [Fintype I] (h : Balanced (spine P) (partner m) w) :
    Equal m w := by
  intro i
  refine (amount_eq w i).symm.trans ((h i).trans (Eq.trans ?_ (amount_eq (w ∘ m.matchSide.symm) i)))
  unfold amount
  exact Fintype.sum_equiv m.matchSide _ _ (fun d => by simp [spine,partner]; split <;> simp_all)

theorem ready [Fintype I] (m : Pairing P Q)
    (h : Clean (spine P) (partner m)) (ha : Branch (spine P))
    (hb : Branch (spine Q)) :
    ∃ (w : Side P → ℕ) (n : ℕ) (_ : NeZero n),
      Equal m w ∧ (∀ d, 0 < w d) ∧ Exact (spine P) (partner m) w ∧
      (∀ d, w d + w d < n) ∧
      ∀ i, (∑ j, w ⟨i,j⟩) + (∑ j, w ⟨i,j⟩) < n := by
  have hq : Branch (partner m) := by
    intro i
    obtain ⟨d,e,hd,he,hne⟩ := hb i
    exact ⟨_,_,show partner m (m.matchSide.symm d) = i by simpa [partner,spine] using hd,
      show partner m (m.matchSide.symm e) = i by simpa [partner,spine] using he,
      fun eq => hne (m.matchSide.symm.injective eq)⟩
  obtain ⟨w,hw,hpos,hx⟩ := weights h ha hq
  let a := ∑ d, w d
  refine ⟨w,a+a+1,⟨Nat.succ_ne_zero _⟩,equal_of_balanced hw,hpos,hx,?_,?_⟩
  · intro d
    have hle : w d ≤ a := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ d)
    omega
  intro i
  have hle : (∑ j, w ⟨i,j⟩) ≤ a := by
    unfold a
    rw [Fintype.sum_sigma]
    exact single_le_sum (f := fun i => ∑ j, w ⟨i,j⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

end UniqueShortestPaths.Twist
