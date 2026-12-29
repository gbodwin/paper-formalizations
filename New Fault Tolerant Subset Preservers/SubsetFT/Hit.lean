import Std
namespace SubsetFT.Hit
variable {n L : Nat}
abbrev V (n : Nat) := List (Fin n)
abbrev Family (n : Nat) := List (V n)
def misses (D : Family n) (R : V n) :=
  D.filter fun S => !(R.any fun x => S.contains x)
def score (D : Family n) (x : Fin n) := (D.filter fun S => S.contains x).length

theorem miss_mem {D : Family n} {R S : V n} :
    S ∈ misses D R ↔ S ∈ D ∧ ∀ x, x ∈ R → x ∉ S := by
  simp [misses]

theorem miss_add (D : Family n) (x : Fin n) (R : V n) :
    (misses D (x::R)).length + score (misses D R) x = (misses D R).length := by
  have h := (List.filter_append_perm (fun S : V n => S.contains x) (misses D R)).length_eq
  rw [List.length_append] at h
  have eq : misses D (x::R) = (misses D R).filter (fun S => !S.contains x) := by
    simp [misses,List.filter_filter]
  rw [eq,Nat.add_comm]
  exact h

theorem maximum (D : Family n) (xs : V n) (h : xs ≠ []) :
    ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → score D y ≤ score D x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨y,hy,m⟩ := ih e
    cases Nat.le_total (score D x) (score D y) with
    | inl h =>
      refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun h' => h' ▸ h) (m z)
    | inr h =>
      refine ⟨x,List.mem_cons_self,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|k
      · exact Nat.le_refl _
      · exact Nat.le_trans (m _ k) h

def mass (D : Family n) (xs : V n) := (xs.map (score D)).sum

theorem mass_cons (S : V n) (D : Family n) (xs : V n) :
    mass (S::D) xs = mass D xs + (xs.filter fun x => S.contains x).length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases h : x ∈ S <;> simp [score,h] <;> omega

def Large (D : Family n) (L : Nat) := ∀ S, S ∈ D → S.Nodup ∧ L ≤ S.length

theorem lower (D : Family n) (h : Large D L) : L * D.length ≤ mass D (List.finRange n) := by
  induction D with
  | nil => simp [mass]
  | cons S D ih =>
    obtain ⟨nd,k⟩ := h S List.mem_cons_self
    have le := nd.length_le_of_subset (l₂ := (List.finRange n).filter fun x => S.contains x)
      (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange _,by simpa⟩)
    have rec' := ih (fun s hs => h _ (List.mem_cons_of_mem _ hs))
    rw [mass_cons,List.length_cons,Nat.mul_succ]
    omega

theorem upper (D : Family n) (xs : V n) (x : Fin n)
    (h : ∀ y, y ∈ xs → score D y ≤ score D x) : mass D xs ≤ xs.length * score D x := by
  induction xs with
  | nil => simp [mass]
  | cons y xs ih =>
    have k := h y List.mem_cons_self
    have j := ih (fun _ hz => h _ (List.mem_cons_of_mem _ hz))
    unfold mass at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem greedy (D : Family n) (h : Large D L) (hn : 0 < n) (k : Nat) :
    ∃ R : V n, R.length ≤ k ∧ (n+k*L)*(misses D R).length ≤ n*D.length := by
  induction k with
  | zero => exact ⟨[],by simp,by simp only [Nat.zero_mul,Nat.add_zero]; exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)⟩
  | succ k ih =>
    obtain ⟨R,l,b⟩ := ih
    let M := misses D R
    have hM : Large M L := fun s hs => h s (miss_mem.mp hs).1
    obtain ⟨x,_,m⟩ := maximum M (List.finRange n) (by intro eq; have := congrArg List.length eq; simp at this; omega)
    have le := Nat.le_trans (lower M hM) (upper M _ x m)
    rw [List.length_finRange] at le
    refine ⟨x::R,by simpa,?_⟩
    have eq : (misses D (x::R)).length + score M x = M.length := miss_add D x R
    have dec : (misses D (x::R)).length ≤ M.length := by omega
    have lim := Nat.le_trans (Nat.mul_le_mul_left L dec) le
    have extra := Nat.mul_le_mul_left (k*L) dec
    apply Nat.le_trans _ b
    change _ ≤ (n+k*L)*M.length
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    have eq' := congrArg (n * ·) eq
    rw [Nat.mul_add] at eq'
    omega

theorem hit (D : Family n) (h : Large D L) (hn : 0 < n) {k d : Nat}
    (budget : n ≤ k*L) (small : D.length < 2^d) :
    ∃ R : V n, R.length ≤ d*k ∧ ∀ S, S ∈ D → ∃ x, x ∈ R ∧ x ∈ S := by
  induction d generalizing D with
  | zero =>
    have : D.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    have := List.eq_nil_of_length_eq_zero this
    subst D; exact ⟨[],by simp,by simp⟩
  | succ d ih =>
    obtain ⟨R,l,b⟩ := greedy D h hn k
    let M := misses D R
    have hM : Large M L := fun s hs => h s (miss_mem.mp hs).1
    have le := Nat.le_trans (Nat.mul_le_mul_right M.length (Nat.add_le_add_left budget n)) b
    rw [Nat.add_mul,← Nat.mul_add] at le
    have e := Nat.le_of_mul_le_mul_left le hn
    rw [Nat.pow_succ] at small
    obtain ⟨Q,ll,cov⟩ := ih M hM (by omega)
    refine ⟨Q ++ R,by rw [List.length_append,Nat.succ_mul]; omega,?_⟩
    intro S hs
    by_cases hh : ∃ x, x ∈ R ∧ x ∈ S
    · obtain ⟨x,hx,hx'⟩ := hh
      exact ⟨x,List.mem_append_right _ hx,hx'⟩
    · obtain ⟨x,hx,hx'⟩ := cov S (miss_mem.mpr ⟨hs,fun x hx h' => hh ⟨x,hx,h'⟩⟩)
      exact ⟨x,List.mem_append_left _ hx,hx'⟩
end SubsetFT.Hit
