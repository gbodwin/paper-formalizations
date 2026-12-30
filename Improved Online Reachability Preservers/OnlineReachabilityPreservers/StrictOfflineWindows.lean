import OnlineReachabilityPreservers.LocalOfflineMoment
import OnlineReachabilityPreservers.LocalFullOnBaseCounting

/-! Appendix B. Count all tuples with strictly following vertices,
including windows on the base itself. -/
namespace OnlineReachabilityPreservers
open Finset
variable {V I : Type*} [LinearOrder V] [Fintype V] [LinearOrder I] [Fintype I]

/-- Windows include their starts in the auxiliary data. Remove those starts
to obtain the strictly following vertices of the sampled system. -/
noncomputable def strictTuples (paths : I → List V) (b : I) (h : ℕ) :=
  (fullListBranchTuples paths b h).filter fun w => w.leftStart ≠ w.x ∧ w.rightStart ≠ w.y

theorem offBase_strict (paths : I → List V) (b : I) (h : ℕ) :
    listOffBaseBranchTuples paths b h ⊆ strictTuples paths b h := by
  intro w hw
  obtain ⟨mem,off⟩ := mem_filter.mp hw
  have data := mem_listBranchTuples.mp mem
  exact mem_filter.mpr ⟨listBranchTuples_subset_full paths b h mem,
    fun eq => data.2.2.1 (eq ▸ data.1.1),fun eq => off (eq ▸ data.2.1.1)⟩

/-- The base can support a strict right window whose endpoint is on the
base. Pay for its starting position and a middle path through the endpoint. -/
theorem strictTuples_bound {paths : I → List V} (free : BridgeFree (SourceAudit.BeforeIn paths) 4)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (b : I) (h L D : ℕ) (cap : ∀ i, (paths i).toFinset.card ≤ L)
    (degree : ∀ v ∈ paths b, (occurrences (fun i => (paths i).toFinset) v).card ≤ D) :
    (strictTuples paths b h).card ≤ (listOffBaseBranchTuples paths b h).card + L^2*D*h := by
  classical
  let Q := (strictTuples paths b h).filter fun w => w.y ∈ paths b
  have sub : strictTuples paths b h ⊆ listOffBaseBranchTuples paths b h ∪ Q := by
    intro w hw
    by_cases onB : w.y ∈ paths b
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,onB⟩)
    obtain ⟨one,two,off,wit⟩ := mem_fullListBranchTuples.mp (mem_filter.mp hw).1
    exact mem_union_left _ (mem_filter.mpr ⟨mem_listBranchTuples.mpr
      ⟨one,two,off,fun hy => (onB hy).elim,wit⟩,onB⟩)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  let rows v := occurrences (fun i => (paths i).toFinset) v
  let candidates := (paths b).toFinset.sigma fun v =>
    range h ×ˢ ((rows v).sigma fun i => (paths i).toFinset)
  have budget : candidates.card ≤ L^2*D*h := by
    unfold candidates
    rw [card_sigma]
    calc
      _ ≤ ∑ _ ∈ (paths b).toFinset, h*(D*L) := by
        apply sum_le_sum
        intro v hv
        rw [card_product,card_range,card_sigma]
        apply Nat.mul_le_mul_left
        exact (sum_le_sum (g := fun _ => L) (fun i _ => cap i)).trans (by
          rw [sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (degree v (List.mem_toFinset.mp hv)))
      _ ≤ L*(h*(D*L)) := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (cap b)
      _ = _ := by ring
  have data (w : Q) := mem_fullListBranchTuples.mp (mem_filter.mp (mem_filter.mp w.property).1).1
  have onB (w : Q) : w.val.y ∈ paths b := (mem_filter.mp w.property).2
  have right (w : Q) : w.val.right = b := by
    by_contra ne
    have step := (data w).2.1
    exact (mem_filter.mp (mem_filter.mp w.property).1).2.2
      (unique ne step.2.1 step.1 step.2.2.1 (onB w))
  let idx := (paths b).idxOf
  have distance (w : Q) : idx w.val.rightStart < idx w.val.y ∧
      idx w.val.y ≤ idx w.val.rightStart + h := by
    have win := (data w).2.1
    rw [right w] at win
    exact ⟨win.2.2.2.1.lt_of_ne fun eq => (mem_filter.mp (mem_filter.mp w.property).1).2.2
      ((List.idxOf_inj win.1).mp eq),win.2.2.2.2⟩
  let mid (w : Q) := Classical.choose (data w).2.2.2
  let charge (w : Q) : Σ _ : V, ℕ × (Σ _ : I, V) :=
    ⟨w.val.y,idx w.val.y - idx w.val.rightStart - 1,mid w,w.val.x⟩
  have count : Q.attach.card ≤ candidates.card := by
    apply card_le_card_of_injOn charge
    · intro w _
      have diff := distance w
      have step := (Classical.choose_spec (data w).2.2.2).middle_step
      exact mem_sigma.mpr ⟨List.mem_toFinset.mpr (onB w),mem_product.mpr
        ⟨mem_range.mpr (show idx w.val.y - idx w.val.rightStart - 1 < h by omega),
        mem_sigma.mpr ⟨mem_occurrences.mpr (List.mem_toFinset.mpr step.2.1),List.mem_toFinset.mpr step.1⟩⟩⟩
    · intro w _ z _ eq
      apply Subtype.ext
      have y : w.val.y = z.val.y := congrArg (fun a : Σ _ : V, ℕ × (Σ _ : I, V) => a.1) eq
      have x : w.val.x = z.val.x := congrArg (fun a : Σ _ : V, ℕ × (Σ _ : I, V) => a.2.2.2) eq
      have diff : idx w.val.y - idx w.val.rightStart - 1 =
          idx z.val.y - idx z.val.rightStart - 1 :=
        congrArg (fun a : Σ _ : V, ℕ × (Σ _ : I, V) => a.2.1) eq
      have same : w.val.rightStart = z.val.rightStart := by
        apply (List.idxOf_inj (data w).2.1.1).mp
        have dw := distance w
        have dz := distance z
        rw [y] at dw diff
        change idx w.val.rightStart = idx z.val.rightStart
        omega
      have left := listBranchWindow_unique free unique (data w).2.2.1 (data w).1 (x.symm ▸ (data z).1)
      exact (show ∀ a c : BranchTuple V I, a.left = c.left → a.right = c.right →
        a.leftStart = c.leftStart → a.rightStart = c.rightStart → a.x = c.x → a.y = c.y → a = c by
          rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩; simp; tauto)
        w.val z.val left.1 ((right w).trans (right z).symm) left.2 same x y
  rw [card_attach] at count
  exact count.trans budget

/-- Lemma 41 for all strictly following windows, including base branches. -/
theorem lemma41_strict_windows {paths : I → List V} (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn paths) 4)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (base : I) (h D : ℕ) {n L C b : ℝ} (hn : 1 ≤ n) (hD : 0 < D) (hdn : (D : ℝ) ≤ n)
    (hL : 0 < L) (hC : 0 < C) (hb₀ : 1/2 < b) (hb₁ : b ≤ 1)
    (ambient : ((listBranchSupport paths base h).card : ℝ) ≤ n)
    (cap : ∀ i, ((paths i).length : ℝ) ≤ L)
    (degrees : ∀ u ∈ listBranchSupport paths base h, (occurrences (fun i => (paths i).toFinset) u).card ≤ D)
    (subfamily : ∀ J : Finset I,
      let p : ℝ := J.card
      (∑ i : J, ((restrictListPaths paths (listBranchSupport paths base h) J i).length : ℝ)) ≤
        C * max n (max (n^(3/4 : ℝ)*p^(1/2 : ℝ)) (max (n^(2-2*b)*p^b) p))) :
    ((strictTuples paths base h).card : ℝ) ≤
      L^2*D*h + (2*C*n*L + Real.exp 8 * (max 1 C)^2 * (2+Real.log n) * n^(3/2 : ℝ) +
      (2*C+(1/(2*b-1)+1)*C^(1/b))*n^(1/b)*(D : ℝ)^((2*b-1)/b)) := by
  have bound := strictTuples_bound free unique base h ⌊L⌋₊ D (fun i =>
    (List.toFinset_card_le _).trans (Nat.le_floor (cap i))) (fun v hv =>
      degrees v (mem_listBranchSupport.mpr ⟨base,v,hv,hv,hv,le_rfl,Nat.le_add_right ..⟩))
  rw [add_comm] at bound
  have cast := Nat.cast_le (α := ℝ) |>.mpr bound
  push_cast at cast
  refine cast.trans (add_le_add ?_ (lemma41_list_sampled_upper simple free unique base h D
    hn hD hdn hL hC hb₀ hb₁ ambient cap degrees subfamily))
  have floor := Nat.floor_le hL.le
  gcongr

end OnlineReachabilityPreservers
