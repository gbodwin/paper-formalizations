import Hierarchy.Packing

/-! §3. Partition an arbitrary walk into at most ℓ intervals. If some
cannot be spanned, keep exactly a prefix and suffix plus the two center
access paths. This works even for a shorter last interval. -/
set_option autoImplicit false
namespace Hierarchy.Upper
variable {V : Type} {G S : Graph V} {x y z : V} {n m : ℕ}

def Near (G : Graph V) (x y : V) (n : ℕ) := ∃ i, Walk G.adj x y i ∧ i ≤ n

theorem Near.refl (G : Graph V) (x : V) : Near G x x 0 := ⟨_,.nil _,le_rfl⟩

theorem Near.flip (h : Near G x y n) : Near G y x n := by
  obtain ⟨i,w,l⟩ := h
  exact ⟨i,w.rev.mono fun _ _ e => G.symm e,l⟩

theorem Near.weaken (h : Near G x y n) (e : n ≤ m) : Near G x y m := by
  obtain ⟨i,w,l⟩ := h
  exact ⟨i,w,l.trans e⟩

theorem Near.trans (h : Near G x y n) (l : Near G y z m) : Near G x z (n+m) := by
  obtain ⟨i,w,g⟩ := h
  obtain ⟨j,v,f⟩ := l
  exact ⟨_,w.join v,Nat.add_le_add g f⟩

theorem Near.lift (h : Near S x y n) (e : ∀ x y, S.adj x y → G.adj x y) : Near G x y n := by
  obtain ⟨i,w,l⟩ := h
  exact ⟨i,w.mono e,l⟩

theorem divide (w : Walk G.adj x y n) (a : ℕ) (ha : a ≤ n) :
    ∃ z, Walk G.adj x z a ∧ Walk G.adj z y (n-a) := by
  induction w generalizing a with
  | nil =>
    have : a = 0 := by omega
    subst a
    exact ⟨_,.nil _,.nil _⟩
  | step e =>
    rcases Nat.eq_zero_or_pos a with h|h
    · subst a; exact ⟨_,.nil _,.step e⟩
    · have : a = 1 := by omega
      subst a; exact ⟨_,.step e,.nil _⟩
  | @join x y z i j u v ih jh =>
    by_cases e : a ≤ i
    · obtain ⟨b,g,h⟩ := ih a e
      exact ⟨b,g, by rw [show i+j-a = i-a+j by omega]; exact h.join v⟩
    · obtain ⟨b,g,h⟩ := jh (a-i) (by omega)
      exact ⟨b, by rw [show a = i+(a-i) by omega]; exact u.join g,
        by rw [show i+j-a = j-(a-i) by omega]; exact h⟩

def Access (S : Graph V) (A : Set V) (I : ℕ) (x : V) := ∃ u ∈ A, Near S x u I

def Local (G S : Graph V) (A : Set V) (p C I : ℕ) :=
  ∀ x y n, Walk G.adj x y n → n ≤ p → Near S x y (n+C) ∨
    (Access S A I x ∧ Access S A I y)

def Broken (G S : Graph V) (A : Set V) (n C I ℓ : ℕ) (x y : V) :=
  ∃ s t a b m i j, a+m+b=n ∧ i+j < ℓ ∧
    Near G x s a ∧ Near G s t m ∧ Near G t y b ∧
    Near S x s (a+i*C) ∧ Near S t y (b+j*C) ∧ Access S A I s ∧ Access S A I t

theorem intervals {p C I : ℕ} {A : Set V} (locality : Local G S A p C I) (ℓ : ℕ)
    (w : Walk G.adj x y n) (hn : n ≤ ℓ*p) :
    Near S x y (n+ℓ*C) ∨ Broken G S A n C I ℓ x y := by
  induction ℓ generalizing x n with
  | zero =>
    have h0 : n = 0 := by simpa using hn
    have eq : ∀ a b i, Walk G.adj a b i → i = 0 → a = b := by
      intro a b i e hi
      induction e with
      | nil => rfl
      | step => omega
      | join _ _ ih jh => exact (ih (by omega)).trans (jh (by omega))
    rw [eq _ _ _ w h0]
    exact Or.inl ((Near.refl _ _).weaken (by omega))
  | succ ℓ ih =>
    rw [Nat.succ_mul] at hn ⊢
    let a := min p n
    obtain ⟨z,l,r⟩ := divide w a (by unfold a; omega)
    have ha : a ≤ n := min_le_right _ _
    have lt : Near G x z a := ⟨_,l,le_rfl⟩
    have rt : Near G z y (n-a) := ⟨_,r,le_rfl⟩
    rcases locality x z a l (min_le_left _ _) with h|⟨hx,hz⟩ <;>
      rcases ih r (by unfold a; omega) with g|⟨s,t,b,c,m,i,j,e,k,u,v,d,us,ds,hs,ht⟩
    · exact Or.inl ((h.trans g).weaken (by omega))
    · refine Or.inr ⟨s,t,a+b,c,m,i+1,j,by omega,by omega,lt.trans u,v,d,?_,ds,hs,ht⟩
      exact (h.trans us).weaken (by rw [Nat.succ_mul]; omega)
    · exact Or.inr ⟨x,z,0,n-a,a,0,ℓ,by omega,by omega,.refl _ _,lt,rt,
        (Near.refl _ _).weaken (by omega),g,hx,hz⟩
    · exact Or.inr ⟨x,t,0,c,a+b+m,0,j,by omega,by omega,.refl _ _,(lt.trans u).trans v,d,
        (Near.refl _ _).weaken (by omega),ds,hx,ht⟩
end Hierarchy.Upper
