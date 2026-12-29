import SubsetFT.Rectangle
namespace SubsetFT.Rect
variable {n p L : Nat}

/-- Largest feasible integer cutoff, obtained by finite search. -/
def cutoff (n p : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if p*(i+1)^3 ≤ n*n then i+1 else cutoff n p i

theorem cutoff_spec (n p k : Nat) :
    cutoff n p k ≤ k ∧ p*(cutoff n p k)^3 ≤ n*n ∧
    ∀ i, i ≤ k → p*i^3 ≤ n*n → i ≤ cutoff n p k := by
  induction k with
  | zero => simp [cutoff]
  | succ k ih =>
    rw [cutoff]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun _ h _ => h⟩
    · rename_i bad
      refine ⟨by omega,ih.2.1,?_⟩
      intro i h le
      by_cases e : i = k+1
      · subst i; contradiction
      · exact ih.2.2 _ (by omega) le

theorem rounded (hp : 0 < p) (size : p ≤ n*n) :
    let l := cutoff n p n
    0 < l ∧ l ≤ n ∧ p*l^3 ≤ n*n ∧ n*n ≤ p*(2*l)^3 := by
  have hn : 0 < n := by cases n <;> simp_all
  obtain ⟨le,h,maximal⟩ := cutoff_spec n p n
  have pos := maximal 1 hn (by simpa)
  refine ⟨pos,le,h,?_⟩
  by_cases eq : cutoff n p n = n
  · rw [eq]
    calc
      n*n = 1*n^2 := by simp [Nat.pow_succ]
      _ ≤ p*(2*n)^3 := Nat.mul_le_mul hp (Nat.le_trans
        (Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide))
        (Nat.pow_le_pow_left (by omega) _))
  · have lo : n*n ≤ p*(cutoff n p n + 1)^3 := by
      apply Nat.le_of_not_gt
      intro k
      have := maximal _ (show cutoff n p n + 1 ≤ n by omega) (Nat.le_of_lt k)
      omega
    exact Nat.le_trans lo (Nat.mul_le_mul_left p (Nat.pow_le_pow_left (by omega) _))

def coefficient (dir : Bool) (n : Nat) := 10 + 2*depth n*(2*price dir n+2)
def cap (dir : Bool) (n p : Nat) := (2*coefficient dir n)^3 * n^4 * p

theorem end_cost (pos : 0 < L) (lim : p*L^3 ≤ n*n) :
    p*extra L*L ≤ 10*(n*n) := by
  have h : extra L ≤ 10*(L*L) := by
    have ll : L ≤ L*L := by simpa using Nat.mul_le_mul_left L (show 1 ≤ L from pos)
    unfold extra
    rw [Nat.mul_assoc 2 (L+1),Nat.mul_left_comm (L+1) 2 L,Nat.succ_mul L L]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left p h))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 10 lim)
  apply Nat.le_of_eq
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem cube {m c : Nat} (pos : 0 < L) (size : m*L ≤ c*(n*n))
    (low : n*n ≤ p*(2*L)^3) : m^3 ≤ (2*c)^3*n^4*p := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := 3))
  calc
    m^3*L^3 = (m*L)^3 := (Nat.mul_pow _ _ _).symm
    _ ≤ (c*(n*n))^3 := Nat.pow_le_pow_left size _
    _ = c^3*n^4*(n*n) := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      ac_rfl
    _ ≤ c^3*n^4*(p*(2*L)^3) := Nat.mul_le_mul_left _ low
    _ = (2*c)^3*n^4*p*L^3 := by rw [Nat.mul_pow,Nat.mul_pow 2 c]; ac_rfl

theorem total {m r : Nat} {dir : Bool} (pos : 0 < L) (le : L ≤ n)
    (lim : p*L^3 ≤ n*n) (low : n*n ≤ p*(2*L)^3)
    (lr : r ≤ depth n*(n/L+1))
    (len : m ≤ p*extra L + n*r*(2*price dir n+2)) :
    m^3 ≤ cap dir n p := by
  apply cube pos _ low
  have k : (n/L+1)*L ≤ 2*n := by
    have := Nat.mul_div_le n L
    rw [Nat.succ_mul,Nat.mul_comm (n/L)]; omega
  have rl : r*L ≤ depth n*(2*n) := by
    apply Nat.le_trans (Nat.mul_le_mul_right L lr)
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ k
  apply Nat.le_trans (Nat.mul_le_mul_right L len)
  rw [Nat.add_mul,coefficient,Nat.add_mul]
  apply Nat.add_le_add (end_cost pos lim)
  calc
    n*r*(2*price dir n+2)*L = (n*(2*price dir n+2))*(r*L) := by ac_rfl
    _ ≤ (n*(2*price dir n+2))*(depth n*(2*n)) := Nat.mul_le_mul_left _ rl
    _ = 2*depth n*(2*price dir n+2)*(n*n) := by ac_rfl

theorem rect_bound {dir : Bool} {G : Rel n} (mode : Mode dir G (unit n))
    (simple : ∀ x, ¬G x x) (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) :
    ∃ D : Edges n, D.length^3 ≤ cap dir n (S.length*T.length) ∧
      Preserves G (keep G D) (unit n) (productPairs S T) (single true true) := by
  have sl := ndS.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  have tl := ndT.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl tl
  by_cases hp : 0 < S.length*T.length
  · have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left hp) tl
    obtain ⟨pos,le,h,low⟩ := rounded hp (Nat.mul_le_mul sl tl)
    let l := cutoff n (S.length*T.length) n
    have choice : n ≤ (n/l+1)*l := by
      have := Nat.div_add_mod n l
      have := Nat.mod_lt n (show 0 < l from pos)
      rw [Nat.succ_mul,Nat.mul_comm (n/l)]; omega
    have positive' : Positive G (refineCost (unit n)) := fun _ _ _ z =>
      Nat.not_succ_le_zero 0 z.1
    obtain ⟨R,lr,hit⟩ := landmarks positive' hn choice
    obtain ⟨B,lb,hub⟩ := hubs mode simple R
    obtain ⟨D,len,k⟩ := rectangle hub hit S T
    exact ⟨D,total pos le h low lr (Nat.le_trans len (Nat.add_le_add_left lb _)),k⟩
  · refine ⟨[],Nat.zero_le _,preserves_of_route (fun _ _ e => e.1) ?_⟩
    rintro _ _ s t ⟨hs,ht⟩
    exact False.elim (hp (Nat.mul_pos (List.length_pos_of_mem hs) (List.length_pos_of_mem ht)))
end SubsetFT.Rect
