import ReachabilityPreservers.ShortSystem
namespace ReachabilityPreservers.Short.LP
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {B : ℕ} {L : LP I J}

theorem exists_norm (yes : ∃ y, L.feasible y) (nn : ∀ y, L.feasible y → 0 ≤ val L.c y) :
    ∃ y, Norm L.system none y := by
  obtain ⟨x,z,v,u,g,k,e,t⟩ := complete yes nn
  let y := pack 1 v (fun i => max (x i) 0) (fun i => max (-x i) 0) z (fun j => L.slack j x)
  have p : primal y = x := by
    funext i
    simp only [primal,y,pack]
    grind
  refine ⟨y,rfl,?_,(identities y rfl).mpr ?_⟩
  · rintro (_|(_|((i|i)|(j|j))))
    · exact zero_le_one
    · exact (nn x u).trans e.le
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact g j
    · exact u j
  · rw [p]
    exact ⟨e,t,fun _ => rfl,k⟩

abbrev Code (I J : Type*) := Col I J → ℕ
def decode (p : Code I J) (i : Col I J) := (p i:ℚ)/p none
def cost (p : Code I J) := decode p (some none)

def accept (L : LP I J) (p : Code I J) : Bool :=
  decide (0 < p none ∧ ∀ j, dot (L.system j) p = 0)

variable {p : Code I J}
theorem checked (h : L.accept p = true) :
    L.verify (primal (decode p)) (dual (decode p)) (cost p) = true := by
  obtain ⟨d,s⟩ := of_decide_eq_true h
  have g : (0:ℚ) < p none := by exact_mod_cast d
  have a : decode p none = 1 := div_self g.ne'
  have n (i) : 0 ≤ decode p i := div_nonneg (by positivity) g.le
  have m (j) : val (L.system j) (decode p) = 0 := by
    have z : (dot (L.system j) p:ℚ) = 0 := by rw [s];simp
    unfold dot at z
    push_cast at z
    simp only [val,decode,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,z,zero_mul]
  obtain ⟨e,t,u,k⟩ := (identities _ a).mp m
  exact check.mpr ⟨fun j => (u j).symm ▸ (show 0 ≤ extra (decode p) j from n _),
    fun _ => n _,k,e,t⟩

def budget (n m B : ℕ) := width (n+n+(m+m)+1+1) (m+n+1+1) B

theorem short (f : L.fits B) (yes : ∃ y, L.feasible y)
    (nn : ∀ y, L.feasible y → 0 ≤ val L.c y) :
    ∃ p, L.accept p = true ∧
      ∀ i, p i ≤ 2^budget (Fintype.card I) (Fintype.card J) B := by
  obtain ⟨p,u,h⟩ := small (coefficients f) (clear_den (exists_norm yes nn).choose_spec)
  refine ⟨p,decide_eq_true u,fun i => ?_⟩
  simpa only [Col,Eqn,Fintype.card_option,Fintype.card_sum,budget] using
    (h i).trans (bound_le _ _ _)

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem widths {w : ℕ} (d : 0 < p none) (h : ∀ i, p i ≤ 2^w) :
    (∀ i, Run.Width w (primal (decode p) i)) ∧
    (∀ j, Run.Width w (dual (decode p) j)) ∧ Run.Width w (cost p) := by
  have g : (p none:ℤ) ≠ 0 := by omega
  have k (i) : Run.Width w (decode p i) :=
    ⟨p i,p none,by simpa using h i,by simpa using h none,g,by simp [decode]⟩
  refine ⟨fun i => ?_,fun _ => k _,k _⟩
  let a : Col I J := some (some (.inl (.inl i)))
  let b : Col I J := some (some (.inl (.inr i)))
  refine ⟨(p a:ℤ)-p b,p none,?_,by simpa using h none,g,?_⟩
  · have := h a
    have := h b
    omega
  · simp [primal,decode,a,b,sub_div]
end ReachabilityPreservers.Short.LP
