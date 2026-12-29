import PartialEFT.Sharp

namespace PartialEFT.Structural
open Finset Incidence
variable {n t m k j a b u : ℕ}

/-- Girth strictly greater than 2k, expressed by cutting a cycle at one edge.
Deleting a closed subwalk cannot introduce the missing edge. -/
def High {V E : Type} (G : Graph V E) (k : ℕ) :=
  ∀ (e : E) (p : List E), G.Walk (G.left e) (G.right e) p → e ∉ p → 2*k ≤ p.length

def Realized (n k m : ℕ) :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Graph V E),
    Fintype.card V = n ∧ Fintype.card E = m ∧ High G k

noncomputable def gamma (n k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Realized n k) (n^2)

theorem attained (n k : ℕ) : Realized n k (gamma n k) := by
  classical
  have empty : Realized n k 0 := by
    let G : Graph (Fin n) Empty := ⟨Empty.elim,Empty.elim,fun e => e.elim,fun e => e.elim⟩
    exact ⟨_,_,inferInstance,inferInstance,G,Fintype.card_fin _,by simp,fun e => e.elim⟩
  exact Nat.findGreatest_spec (Nat.zero_le _) empty

theorem maximal (p : Realized n k m) : m ≤ gamma n k := by
  classical
  apply Nat.le_findGreatest _ p
  obtain ⟨V,E,iv,ie,G,h,d,_⟩ := p
  have inj : Function.Injective (fun e => (G.left e,G.right e)) :=
    fun e e' eq => G.simple e e' (Or.inl (Prod.mk.inj eq))
  simpa [sq,h,d] using Fintype.card_le_of_injective _ inj

/-- Only the square-budget, integral-quotient instances of the hypothetical
upper bound at L384–390 are needed. The original order is n*t. -/
def Hypothesis (k b threshold : ℕ) :=
  ∀ n t : ℕ, 0 < t → t ≤ n → threshold ≤ n*t →
  ∀ (V E : Type) [Fintype V] [Fintype E] [LinearOrder E] (G : Graph V E),
    Fintype.card V = n*t →
    ∃ H : Finset E, G.EFT (fun _ => 1) univ H (t^2) (2*k-1) ∧
      H.card ≤ b*(t^2*gamma n k + n*t*t^2)

/-- Only the leading term is required, and only along a subrange
that is available unconditionally for k=7. -/
def Hard (k a threshold : ℕ) :=
  ∀ n t : ℕ, 0 < t → t ≤ n → threshold ≤ n*t → n ≤ t^(2*k) →
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
      (G : Graph V E), Fintype.card V = n*t ∧
      ∀ H : Finset E, G.EFT (fun _ => 1) univ H (t^2) (2*k-1) →
        (t^2)^(k/2)*(n*t)^(k+1) ≤ a*H.card^k

theorem hard_seven : Hard 7 (sizeFactor 1) 2 := by
  intro n t pos cap large small
  have growth : n*t ≤ (1*t^2)^11 := calc
    n*t ≤ t^(2*7)*t := Nat.mul_le_mul_right _ small
    _ = t^15 := by ring
    _ ≤ t^22 := Nat.pow_le_pow_right pos (by decide)
    _ = _ := by ring
  have le : t^2 ≤ n*t := by rw [sq]; exact Nat.mul_le_mul_right _ cap
  obtain ⟨V,E,iv,ie,io,G,s,h⟩ := all_orders large (Nat.one_le_pow 2 t pos) growth le
  exact ⟨V,E,iv,ie,io,G,s,fun H eft => (h H eft).2.1⟩

/-- Choose the least t with n ≤ t^(2k), at each target order n.
The second estimate leaves room to absorb the additive term. -/
theorem choose (hk : 0 < k) (large : u^2*2^(2*k) < n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ n ≤ t^(2*k) ∧ u*t^k < n := by
  have pos : 0 < n := by omega
  have ex : ∃ x : ℕ, n ≤ x^(2*k) := ⟨n,Nat.le_self_pow (by omega) _⟩
  let t := Nat.find ex
  have lo : n ≤ t^(2*k) := Nat.find_spec ex
  have top : t ≤ n := Nat.find_min' ex (Nat.le_self_pow (by omega) _)
  have tp : 0 < t := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_pow (by omega : 2*k ≠ 0)] at lo
    omega
  refine ⟨t,tp,top,lo,?_⟩
  by_cases one : t = 1
  · rw [one,one_pow,mul_one]
    exact lt_of_le_of_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) u).trans
      (Nat.le_mul_of_pos_right _ (by exact Nat.one_le_pow _ _ (by decide)))) large
  have prev : (t-1)^(2*k) < n :=
    lt_of_not_ge (Nat.find_min ex (show t-1 < Nat.find ex from Nat.sub_lt tp (by decide)))
  have bound : t^(2*k) ≤ 2^(2*k)*n := calc
    _ ≤ (2*(t-1))^(2*k) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ prev.le
  have s : (u*t^k)^2 < n^2 := calc
    _ = u^2*t^(2*k) := by rw [mul_pow,← pow_mul,mul_comm k]
    _ ≤ u^2*(2^(2*k)*n) := Nat.mul_le_mul_left _ bound
    _ < _ := by rw [← mul_assoc,sq n]; exact Nat.mul_lt_mul_of_pos_right large pos
  exact lt_of_not_ge fun h => s.not_ge (Nat.pow_le_pow_left h _)

theorem cancel_scale {g : ℕ} (odd : k%2 = 1) (pos : 0 < t)
    (lo : (t^2)^(k/2)*(n*t)^(k+1) ≤ a*m^k)
    (hi : m ≤ b*(t^2*g + n*t*t^2)) :
    n^(k+1) ≤ a*(b*(g+n*t))^k := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (2*k))
  calc
    n^(k+1)*t^(2*k) = n^(k+1)*t^(2*(k/2)+(k+1)) := by
      rw [show 2*(k/2)+(k+1)=2*k by omega]
    _ = (t^2)^(k/2)*(n*t)^(k+1) := by rw [pow_add t,pow_mul t,mul_pow n]; ring
    _ ≤ a*m^k := lo
    _ ≤ a*((b*(g+n*t))*t^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (hi.trans (le_of_eq (by ring))) _)
    _ = _ := by rw [mul_pow _ (t^2),← pow_mul,mul_assoc]

theorem absorb {g : ℕ} (small : a*(2*b)^k*t^k < n)
    (bound : n^(k+1) ≤ a*(b*(g+n*t))^k) :
    n^(k+1) ≤ a*(2*b)^k*g^k := by
  have estimate : ∀ x, g+n*t ≤ 2*x → n^(k+1) ≤ a*(2*b)^k*x^k := by
    intro x h
    refine bound.trans ?_
    rw [mul_assoc a,← mul_pow]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left b h).trans (le_of_eq (by ring))) _)
  by_cases e : n*t ≤ g
  · exact estimate g (by omega)
  have d := estimate (n*t) (by omega)
  rw [pow_succ,mul_pow n,mul_left_comm (a*(2*b)^k)] at d
  exact False.elim (d.not_gt (Nat.mul_lt_mul_of_pos_left small
    (pow_pos (by omega : 0 < n) _)))

def Extremal (k : ℕ) : Prop :=
  ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ edges, Realized n k edges ∧ n^(k+1) ≤ K*edges^k

theorem implication {s r : ℕ} (odd : k%2=1) (up : Hypothesis k b s)
    (low : Hard k a r) : Extremal k := by
  let u := a*(2*b)^k
  refine ⟨u, s+r+u^2*2^(2*k)+1, fun n hn => ?_⟩
  obtain ⟨t,pos,cap,large,small⟩ := choose (by omega : 0 < k) (u := u) (n := n) (by omega)
  have big := Nat.le_mul_of_pos_right n pos
  obtain ⟨V,E,iv,ie,io,G,hg,h⟩ := low n t pos cap (by omega) large
  obtain ⟨H,eft,hi⟩ := up n t pos cap (by omega) V E G hg
  exact ⟨gamma n k,attained n k,absorb small (cancel_scale odd pos (h H eft) hi)⟩

/-- v1 L400–402. This conclusion depends on the proposed structural upper bound. -/
theorem seven {s : ℕ} (up : Hypothesis 7 b s) : Extremal 7 :=
  implication (by decide) up hard_seven

/-- Forward arithmetic in L387–390, conditional on a Moore estimate at y.
Allows either integer rounding of N / sqrt(f) when 1 ≤ f ≤ N. -/
theorem via_moore {N f g y : ℕ} (odd : k%2=1) (ord : y^2*f ≤ 4*N^2)
    (moore : g^k ≤ u*y^(k+1)) (hi : m ≤ b*(f*g+N*f)) :
    m ≤ 2*b*N*f ∨
    m^k ≤ ((2*b)^k*u*4^(k/2+1))*f^(k/2)*N^(k+1) := by
  by_cases e : f*g ≤ N*f
  · left
    exact hi.trans ((Nat.mul_le_mul_left b (by omega : f*g+N*f ≤ 2*(N*f))).trans
      (le_of_eq (by ring)))
  right
  have eq : k+1 = 2*(k/2+1) := by omega
  have res : f^k*y^(k+1) ≤ 4^(k/2+1)*f^(k/2)*N^(k+1) := calc
    _ = f^(k/2)*(y^2*f)^(k/2+1) := by
      rw [eq,pow_mul,mul_pow (y^2),← mul_assoc,mul_right_comm,← pow_add,
        show k/2+(k/2+1) = k by omega]
    _ ≤ f^(k/2)*(4*N^2)^(k/2+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ord _)
    _ = _ := by rw [eq,pow_mul N,mul_pow]; ring
  calc
    m^k ≤ (2*b*(f*g))^k := Nat.pow_le_pow_left
      (hi.trans ((Nat.mul_le_mul_left b (by omega : f*g+N*f ≤ 2*(f*g))).trans
        (le_of_eq (by ring)))) _
    _ = (2*b)^k*(f^k*g^k) := by rw [mul_pow,mul_pow f]
    _ ≤ (2*b)^k*(f^k*(u*y^(k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ moore)
    _ = ((2*b)^k*u)*(f^k*y^(k+1)) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ (f^(k/2)) (N^(k+1)),mul_assoc ((2*b)^k*u),
                   ← mul_assoc (4^(k/2+1))]
      exact Nat.mul_le_mul_left _ res


/-- Checking simple detours is equivalent to checking arbitrary walks. -/
theorem high_iff {V E : Type} (G : Graph V E) :
    High G k ↔ ∀ (e : E) (p : List E), G.Walk (G.left e) (G.right e) p →
      G.Simple (G.left e) (G.right e) p → e ∉ p → 2*k ≤ p.length := by
  constructor
  · exact fun h e p w _ a => h e p w a
  intro h e p w a
  obtain ⟨q,v,s,d⟩ := w.reduce
  exact (h e q v s (fun z => a (d.subset z))).trans d.length_le

/-- Even rounding the quotient up meets the order hypothesis in via_moore. -/
theorem rounded {N f y : ℕ} (n : 1 ≤ N) (cap : f ≤ N)
    (before : (y-1)^2*f ≤ N^2) : y^2*f ≤ 4*N^2 := by
  by_cases small : y ≤ 1
  · calc
      _ ≤ 1^2*N := Nat.mul_le_mul (Nat.pow_le_pow_left small _) cap
      _ ≤ _ := by nlinarith
  calc
    _ ≤ (2*(y-1))^2*f := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 4*((y-1)^2*f) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 before

end PartialEFT.Structural
