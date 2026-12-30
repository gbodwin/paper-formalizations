import Baseline
set_option autoImplicit false
namespace Bridge.Clean
variable {n p k T a b j K B : Nat} {o : Bool} {A I : Nat → Nat}

def needed (a b W r : Nat) := a * span W r 1 / b + 1

/-- The only additional detour input is on dense regular systems, and
a different system under the same budgets may supply the protected cuts. -/
def LocalTest (o : Bool) (n p k a b B : Nat) : Prop :=
  ∀ (Q V : Type) (E : Edge Q V) (ord : Q → Q → Prop)
    (s : Rows Q V) (l : List Q) (v : List V) (q M : Nat),
    Mode o ord → Data E s l v → Free E ord k → l.length ≤ p →
    Regular s Prod.fst l q M → Regular s Prod.snd v n M → 4*l.length < s.length →
    Supply o n l.length k s.length (span s.length l.length 1) (needed a b s.length l.length) B

theorem regularADP (hn : 2 ≤ n) (room : p ≤ n*n) (hk : 2 ≤ k) (hb : 0 < b)
    (cap : ∀ r, 0 < r → r ≤ p → Preserver n r a b (A r))
    (protect : LocalTest o n p k a b B) :
    Test o n p k (fun r => (max 36 (B*5)*A r)^4) := by
  intro Q V E ord s l v q M mode d free rp left right
  have pos := left.size.1
  have bound := cap l.length pos rp
  apply Nat.pow_le_pow_left
  by_cases high : 4*l.length < s.length
  · have h := protect _ _ _ _ _ _ _ _ _ mode d free rp left right high
    have width := scales pos (show 0 < 1 by decide) (show 0 < 1 by decide)
      (T := s.length) (by omega) (show 1 ≤ 1*1 by decide)
    have lt : a*span s.length l.length 1 < b*needed a b s.length l.length :=
      Nat.lt_mul_div_succ _ hb
    exact Nat.le_trans (h.bound hk bound width.1 lt width.2.2)
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  have low := bound.baseline hn (Nat.le_trans rp room)
  exact Nat.le_trans (by omega : s.length ≤ 36*A l.length)
    (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))

/-- The transfer is instantiated at a single stretch shared by all budgets.
The scaling assumption is separate from demand monotonicity. -/
theorem Winner.adp (win : Winner o n p k T j) (hn : 2 ≤ n)
    (room : p ≤ n*n) (hk : 2 ≤ k) (hb : 0 < b)
    (cap : ∀ r, 0 < r → r ≤ p → Preserver n r a b (A r))
    (protect : LocalTest o n p k a b B)
    (scale : ∀ r, 0 < r → r ≤ p → A r ^ 4 * (p+j) ≤ A p ^ 4 * (r+j)) :
    T ≤ 160 * (max 36 (B*5)*A p) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [Nat.mul_pow 160]
  apply win.transfer _ (regularADP hn room hk hb cap protect)
  intro r hr le
  rw [Nat.mul_pow,Nat.mul_pow (max 36 (B*5)) (A p),Nat.mul_assoc,Nat.mul_assoc _ (A p ^ 4)]
  exact Nat.mul_le_mul_left _ (scale r hr le)

/-- The first half of the comparison sought in v4 Theorem 51. The statement
keeps the exact RP-to-infinite extremum comparison as an explicit inequality. -/
def InfiniteMax (o : Bool) (n p U : Nat) :=
  Feasible o n p p U ∧ ∀ m, Feasible o n p p m → m ≤ U

theorem feasibleForever {U : Nat} (h : Feasible o n p p U) (k : Nat) :
    Feasible o n p k U := by
  obtain ⟨Q,V,E,ord,s,l,v,mode,d,free,eq,nv,len⟩ := h
  refine ⟨Q,V,E,ord,s,l,v,mode,d,?_,eq,nv,len⟩
  intro r m w e _ z
  let labels := fun i => if i < m then e i else r
  have fits : ∀ i ∈ List.range (m+1), labels i ∈ l := by
    intro i hi
    unfold labels
    split
    · next lt => exact d.row (e i,w i) (d.sys.support (z.step i lt)).1
    · exact d.row (r,w 0) (d.sys.support z.river).1
  have size := cardMap List.nodup_range l fits (by
    intro i hi j' hj h'
    have a' := List.mem_range.mp hi
    have b' := List.mem_range.mp hj
    unfold labels at h'
    split at h' <;> split at h'
    · rcases Nat.lt_trichotomy i j' with lt|eq'|gt
      · exact False.elim (z.paths i j' lt (by omega) h')
      · exact eq'
      · exact False.elim (z.paths j' i gt (by omega) h'.symm)
    · exact False.elim (z.diff i (by omega) h')
    · exact False.elim (z.diff j' (by omega) h'.symm)
    omega)
  rw [List.length_range,eq] at size
  exact free size z

theorem firstComparison (hn : 2 ≤ n) (hp : 0 < p) (room : p ≤ n*n) (hk : 3 ≤ k)
    (opt : Maximum false n p k T) (infimum : ∀ r, 0 < r → r ≤ p → InfiniteMax false n r (I r))
    (base : j*j ≤ n)
    (cap : ∀ r, 0 < r → r ≤ p → Preserver n r 2 1 (K*I r))
    (protect : LocalTest false n p k 2 1 4)
    (scale : ∀ r, 0 < r → r ≤ p → I r ^ 4 * (p+j) ≤ I p ^ 4 * (r+j)) :
    I p ≤ T ∧ T ≤ 5760*(K*I p) := by
  refine ⟨opt.2 _ (feasibleForever (infimum p hp (Nat.le_refl _)).1 k),?_⟩
  have win := winnerOffset (by omega) hp opt hk base
  have bound := win.adp (A := fun r => K*I r) hn room (by omega) (by decide) cap protect
    (fun r hr le => by
      rw [Nat.mul_pow,Nat.mul_pow K (I p),Nat.mul_assoc,Nat.mul_assoc _ (I p ^ 4)]
      exact Nat.mul_le_mul_left _ (scale r hr le))
  rw [← Nat.mul_assoc] at bound
  exact bound

end Bridge.Clean
