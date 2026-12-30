import OnlineReachabilityPreservers.SplitClosedCleaning
import OnlineReachabilityPreservers.LocalOnlineLimit
import OnlineReachabilityPreservers.LocalOfflineBound

/-! Approved Appendix A and B cleaning. Both the indexed convention and
feasible distinct nonempty families are treated. The constant is absolute. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed
open Finset Filter Topology
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {half distinct : Bool} {bound : ℕ → Prop}

def mass (paths : Fin p → List (Fin n)) := ∑ i, (paths i).length

def Family (distinct half : Bool) (bound : ℕ → Prop) (paths : Fin p → List (Fin n)) : Prop :=
  (distinct = true → Function.Injective paths) ∧
  (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ Legal half bound paths

def Clean (distinct half : Bool) (bound : ℕ → Prop) (n p M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ paths : Fin q → List (Fin v),
    Family distinct half bound paths ∧ M ≤ 3528 * mass paths ∧ mass paths ≤ M ∧
    listOutputAverageCaps paths

private theorem one_row {v : ℕ} (hv : 0 < v) (fits : v ≤ n) (hp : 0 < p)
    (large : M ≤ 3528*v) (small : v ≤ M) : Clean distinct half bound n p M := by
  let clean : Fin 1 → List (Fin v) := fun _ => List.finRange v
  have simple (i : Fin 1) : (clean i).Nodup := List.nodup_finRange v
  have length (i : Fin 1) : (clean i).length = v := List.length_finRange
  have nonempty (i : Fin 1) : clean i ≠ [] := List.length_pos_iff.mp ((length i).symm ▸ hv)
  have legal : Legal half bound clean := by
    intro k _
    apply Free.of_full
    intro W J _ S f d _
    exact ⟨fun b => f.last_ne b (Subsingleton.elim _ _)⟩
  have size : mass clean = v := by simp [mass,length]
  refine ⟨v,fits,1,hp,clean,⟨fun _ _ _ _ => Subsingleton.elim _ _,
    fun i => ⟨nonempty i,simple i⟩,legal⟩,by rwa [size],by rwa [size],?_⟩
  exact outputAverageCaps_of_uniform clean simple (d := 1)
    (fun x => by simp [occurrences,clean]) length

private theorem singles (hn : 0 < n) :
    ∃ paths : Fin p → List (Fin n), Family false half bound paths ∧ mass paths = p := by
  let clean : Fin p → List (Fin n) := fun _ => [⟨0,hn⟩]
  have legal : Legal half bound clean := by
    intro k _
    apply Free.of_full
    intro W J _ S f d _
    refine ⟨fun b => ?_⟩
    have e := f.step b.riverStep
    exact listBefore_ne e ((List.mem_singleton.mp e.1).trans (List.mem_singleton.mp e.2.1).symm)
  exact ⟨clean,⟨by simp,fun i => by simp [clean],legal⟩,by simp [mass,clean]⟩

/-- Each original row has at most one possible step, so the incidence
condition makes the projected bridge labels injective. A projected vertex
can repeat, but the two layers rule out every chain of length two. -/
private def frozenRectangleVertex {r w : ℕ} (block : Fin r) (side : Fin 2) (offset : Fin w) :
    Fin (r*(2*w)) :=
  finProdFinEquiv (block,finProdFinEquiv (side,offset))

private def frozenRectangleCoords {r w : ℕ} (i : Fin (r*(w*w))) : Fin r × (Fin w × Fin w) :=
  let pair : Fin r × Fin (w*w) := finProdFinEquiv.symm i
  (pair.1,finProdFinEquiv.symm pair.2)

private theorem frozenRectangleCoords_injective {r w : ℕ} :
    Function.Injective (@frozenRectangleCoords r w) := by
  intro x y same
  apply (finProdFinEquiv : Fin r × Fin (w*w) ≃ Fin (r*(w*w))).symm.injective
  have blocks := congrArg (fun z : Fin r × (Fin w × Fin w) => z.1) same
  have offsets := congrArg (fun z : Fin r × (Fin w × Fin w) => z.2) same
  exact Prod.ext blocks ((finProdFinEquiv : Fin w × Fin w ≃ Fin (w*w)).symm.injective offsets)

private theorem frozenRectangleVertex_eq {r w : ℕ} {a b : Fin r} {s t : Fin 2} {i j : Fin w}
    (eq : frozenRectangleVertex a s i = frozenRectangleVertex b t j) :
    a = b ∧ s = t ∧ i = j := by
  have outer := (finProdFinEquiv : Fin r × Fin (2*w) ≃ Fin (r*(2*w))).injective eq
  have inner := (finProdFinEquiv : Fin 2 × Fin w ≃ Fin (2*w)).injective (congrArg Prod.snd outer)
  exact ⟨congrArg Prod.fst outer, congrArg Prod.fst inner, congrArg Prod.snd inner⟩

private theorem frozenRectangleRows_step {r w : ℕ} {i : Fin (r*(w*w))} {x y : Fin (r*(2*w))}
    (step : Before (frozenRectangleRows r w) i x y) :
    x = frozenRectangleVertex (frozenRectangleCoords i).1 0 (frozenRectangleCoords i).2.1 ∧
    y = frozenRectangleVertex (frozenRectangleCoords i).1 1 (frozenRectangleCoords i).2.2 := by
  let coords := frozenRectangleCoords i
  let left := frozenRectangleVertex coords.1 0 coords.2.1
  let right := frozenRectangleVertex coords.1 1 coords.2.2
  have apart : left ≠ right := fun same => (by decide : (0 : Fin 2) ≠ 1) (frozenRectangleVertex_eq same).2.1
  have hx : x = left ∨ x = right := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (show x ∈ [left,right] from step.1)
  have hy : y = left ∨ y = right := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (show y ∈ [left,right] from step.2.1)
  have order : [left,right].idxOf x < [left,right].idxOf y := step.2.2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (Nat.lt_irrefl _ order).elim
  · exact ⟨rfl,rfl⟩
  · simp [apart] at order
  · exact (Nat.lt_irrefl _ order).elim


theorem rectangle (r w : ℕ) : Legal half bound (frozenRectangleRows r w) := by
  intro k _
  apply Free.of_full
  intro W J _ S f d _
  refine ⟨fun b => ?_⟩
  cases d with
  | zero =>
    have river := frozenRectangleRows_step (f.step b.riverStep)
    have arc := frozenRectangleRows_step (f.step (b.arcStep 0))
    have start := frozenRectangleVertex_eq (river.1.symm.trans arc.1)
    have target := frozenRectangleVertex_eq (river.2.symm.trans arc.2)
    exact f.last_ne b (frozenRectangleCoords_injective
      (Prod.ext start.1 (Prod.ext start.2.2 target.2.2))).symm
  | succ q =>
    have left := (frozenRectangleRows_step (f.step (b.arcStep 0))).2
    have right := (frozenRectangleRows_step (f.step (b.arcStep 1))).1
    exact (by decide : (1 : Fin 2) ≠ 0) (frozenRectangleVertex_eq (left.symm.trans right)).2.1

private theorem sparse (hn : 0 < n) (hp : 0 < p) (long : p ≤ M)
    (enough : distinct = true → p ≤ n^2) (low : M ≤ 784*max n p) :
    Clean distinct half bound n p M := by
  by_cases order : p ≤ n
  · rw [max_eq_left order] at low
    exact one_row (v := min n M) (by omega) (by omega) hp (by omega) (by omega)
  rw [max_eq_right (by omega)] at low
  by_cases d : distinct = true
  swap
  · have eq : distinct = false := by cases distinct <;> simp_all
    subst distinct
    -- The concrete constant singleton family gives the uniform caps directly.
    let single : Fin p → List (Fin 1) := fun _ => [0]
    have legal : Legal half bound single := by
      intro k _
      apply Free.of_full
      intro W J _ S f m _
      exact ⟨fun b => listBefore_ne (f.step b.riverStep) (Subsingleton.elim _ _)⟩
    have simple (i : Fin p) : (single i).Nodup := by simp [single]
    have size : mass single = p := by simp [mass,single]
    refine ⟨1,hn,p,le_rfl,single,⟨by simp,fun i => by simp [single],legal⟩,
      by rw [size]; omega,by rwa [size],?_⟩
    apply outputAverageCaps_of_uniform single simple (d := p) (l := 1)
    · intro v
      rw [Subsingleton.elim v 0]
      simp [occurrences,single]
    · intro i
      rfl
  have enoughPairs : p ≤ n*n := by simpa only [pow_two] using enough d
  have twoN : 2 ≤ n := by
    by_contra! tooSmall
    have one : n = 1 := by omega
    simp [one] at enoughPairs
    omega
  let a : ℕ := n/2
  let b := (p/2).sqrt
  let w := min a b
  have aPos : 0 < a := by dsimp [a]; omega
  have bPos : 0 < b := Nat.sqrt_pos.mpr (by omega)
  have byN : 2*w ≤ n := calc
    _ ≤ 2*a := Nat.mul_le_mul_left _ (min_le_left _ _)
    _ ≤ n := by dsimp [a]; omega
  have byP : w*w ≤ p/2 := (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)).trans (Nat.sqrt_le _)
  have capacityA : p ≤ 9*(a*a) := calc
    _ ≤ n^2 := by simpa only [pow_two] using enoughPairs
    _ ≤ (3*a)^2 := Nat.pow_le_pow_left (by dsimp [a]; omega) 2
    _ = _ := by ring
  have capacityB : p ≤ 9*(b*b) := by
    have bound : p/2 < 4*(b*b) := calc
      _ < (b+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ (2*b)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
    have one : 1 ≤ b*b := Nat.mul_pos bPos bPos
    omega
  have capacity : p ≤ 9*(w*w) := by
    rcases le_total a b with ab | ba
    · simpa only [w,min_eq_left ab] using capacityA
    · simpa only [w,min_eq_right ba] using capacityB
  let clean := frozenRectangleRows 1 w
  have length (i : Fin (1*(w*w))) : (clean i).length = 2 := by simp [clean,frozenRectangleRows]
  have simple (i : Fin (1*(w*w))) : (clean i).Nodup := frozenRectangleRows_simple i
  have uniform (v : Fin (1*(2*w))) : (occurrences (fun i => (clean i).toFinset) v).card = w :=
    frozenRectangleRows_degree 1 w v
  have free := frozenRectangleRows_free 1 w 2
  have injective : Function.Injective clean :=
    nontrivial_halfFree_paths_injective simple (fun i => (length i).ge) le_rfl free.halfFree
  have nonempty (i : Fin (1*(w*w))) : clean i ≠ [] := List.length_pos_iff.mp (by rw [length]; decide)
  have size : mass clean = 2*(w*w) := by simp [mass,length,Nat.mul_comm]
  exact ⟨_,by simpa only [one_mul] using byN,_,by simp only [one_mul]; omega,clean,
    ⟨fun _ => injective,fun i => ⟨nonempty i,simple i⟩,rectangle 1 w⟩,by rw [size]; omega,
    by rw [size]; omega,outputAverageCaps_of_uniform clean simple uniform length⟩

/-- For any legal input of positive dimensions with exclusion through at
least two, clean within the given budgets. The dense case uses actual
splits, while the sparse case supplies a separate legal witness. -/
theorem clean_input (hn : 0 < n) (hp : 0 < p) (two : ∃ k, bound k ∧ 2 ≤ k)
    {paths : Fin p → List (Fin n)} (ok : Family distinct half bound paths) :
    Clean distinct half bound n p (mass paths) := by
  obtain ⟨distinctRows,rows,legal⟩ := ok
  have long : p ≤ mass paths := calc
    _ = ∑ _ : Fin p, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (rows i).1
  by_cases low : mass paths ≤ 784*max n p
  · exact sparse hn hp long (fun h => distinctPathCount_le_square paths (distinctRows h)
      (fun i => (rows i).1) (fun i => (rows i).2) le_rfl (legal.half_two two)) low
  obtain ⟨v,hv,q,hq,clean,simple,allowed,large,upper,caps⟩ :=
    dense_clean paths (fun i => (rows i).2) legal hn hp (lt_of_not_ge low)
  have length (i : Fin q) : 2 ≤ (clean i).length := by
    by_contra! short
    have pos : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    have lower := (caps.2 i).1
    change ((mass clean:ℝ)/(Fintype.card (Fin q):ℝ))/4 ≤ ((clean i).length:ℝ) at lower
    rw [Fintype.card_fin] at lower
    have len : ((clean i).length:ℝ) ≤ 1 := by exact_mod_cast (show (clean i).length ≤ 1 by omega)
    have avg : (mass clean:ℝ)/(q:ℝ) ≤ 4 := by linarith
    have small : mass clean ≤ 4*q := by exact_mod_cast (div_le_iff₀ pos).mp avg
    change mass paths ≤ 196 * mass clean at large
    omega
  have inj := nontrivial_halfFree_paths_injective simple length le_rfl (allowed.half_two two)
  have present (i) : clean i ≠ [] := List.length_pos_iff.mp (by have := length i; omega)
  exact ⟨v,hv,q,hq,clean,⟨fun _ => inj,fun i => ⟨present i,simple i⟩,allowed⟩,
    large.trans (Nat.mul_le_mul_right _ (by decide)),upper,caps⟩

def Maximum (distinct half : Bool) (bound : ℕ → Prop) (n p M : ℕ) : Prop :=
  (∃ paths : Fin p → List (Fin n), Family distinct half bound paths ∧ mass paths = M) ∧
  (∀ paths : Fin p → List (Fin n), Family distinct half bound paths → mass paths ≤ M)

theorem attained (feasible : ∃ paths : Fin p → List (Fin n), Family distinct half bound paths) :
    ∃ M, Maximum distinct half bound n p M := by
  classical
  let Families := Fin p → {path : List (Fin n) // path.Nodup}
  let : Fintype Families := inferInstanceAs (Fintype (Fin p → {path : List (Fin n) // path.Nodup}))
  let lists (f : Families) : Fin p → List (Fin n) := fun i => (f i).val
  let choices := (univ : Finset Families).filter fun f => Family distinct half bound (lists f)
  obtain ⟨available,ok⟩ := feasible
  let base : Families := fun i => ⟨available i,(ok.2.1 i).2⟩
  have inside : base ∈ choices := mem_filter.mpr ⟨mem_univ _,ok⟩
  obtain ⟨best,hb,top⟩ := exists_max_image choices (fun f => mass (lists f)) ⟨base,inside⟩
  refine ⟨_,⟨lists best,(mem_filter.mp hb).2,rfl⟩,?_⟩
  intro other legal
  exact top (fun i => ⟨other i,(legal.2.1 i).2⟩) (mem_filter.mpr ⟨mem_univ _,legal⟩)

/-- There are fewer than 3 n! simple words on n letters, including the
empty word. Separate the first letter and recurse on the remainder. -/
theorem simple_count {V : Type} [DecidableEq V] (A : Finset V)
    (S : Finset (List V)) (ok : ∀ l ∈ S, l.Nodup ∧ ∀ x ∈ l, x ∈ A) :
    S.card + (if A.card = 0 then 2 else 1) ≤ 3 * A.card.factorial := by
  generalize e : A.card = t
  induction t generalizing S A with
  | zero =>
    have sub : S ⊆ {[]} := by
      intro l hl
      cases l with
      | nil => simp
      | cons x xs => exact ((card_pos.mpr ⟨x,(ok _ hl).2 x (by simp)⟩).ne' e).elim
    have z := card_le_card sub
    simp at z ⊢
    omega
  | succ t ih =>
    let T (x : V) := (S.filter fun l => l.head? = some x).image List.tail
    let U (x : V) := (T x).image (List.cons x)
    have sub : S ⊆ insert [] (A.biUnion U) := by
      intro l hl
      cases l with
      | nil => exact mem_insert_self _ _
      | cons x xs =>
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,(ok _ hl).2 x (by simp),
          mem_image.mpr ⟨xs,mem_image.mpr ⟨x::xs,mem_filter.mpr ⟨hl,rfl⟩,rfl⟩,rfl⟩⟩)
    let gap := if t = 0 then 2 else 1
    have per (x) (hx : x ∈ A) : (U x).card + gap ≤ 3*t.factorial := by
      have reduced : (A.erase x).card = t := by rw [card_erase_of_mem hx,e]; omega
      refine (Nat.add_le_add_right (card_image_le (s := T x) (f := List.cons x)) gap).trans
        (ih (A.erase x) (T x) ?_ reduced)
      intro l hl
      obtain ⟨word,good,rfl⟩ := mem_image.mp hl
      obtain ⟨inside,head⟩ := mem_filter.mp good
      cases word with
      | nil => simp at head
      | cons a rest =>
        have hx' : a = x := Option.some.inj head
        subst a
        obtain ⟨away,simple⟩ := List.nodup_cons.mp (ok _ inside).1
        exact ⟨simple,fun y hy => mem_erase.mpr
          ⟨fun ee => away (ee ▸ hy),(ok _ inside).2 y (List.mem_cons_of_mem _ hy)⟩⟩
    have ub := (card_le_card sub).trans (card_insert_le _ _)
    have sum := sum_le_sum per
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,e] at sum
    have union : (A.biUnion U).card ≤ ∑ x ∈ A, (U x).card := card_biUnion_le
    have room : 2 ≤ (t+1)*gap := by cases t <;> simp [gap]
    rw [Nat.factorial_succ,ite_eq_right (Nat.succ_ne_zero t)]
    nlinarith only [ub,union,sum,room]

private theorem vacuous (hn : 0 < n) (hp : 0 < p) (low : ¬ ∃ k, bound k ∧ 2 ≤ k)
    {paths : Fin p → List (Fin n)} (ok : Family distinct half bound paths) :
    Clean distinct half bound n p (mass paths) := by
  let M := mass paths
  have pos : 0 < M := by
    have : p ≤ M := calc
      _ = ∑ _ : Fin p, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => List.length_pos_of_ne_nil (ok.2.1 i).1
    omega
  by_cases short : M < n
  · exact one_row (v := M) pos short.le hp (by change M ≤ _; omega) le_rfl
  have cap : M ≤ p*n := by
    have len (i) : (paths i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (ok.2.1 i).2]
      simpa using card_le_univ (paths i).toFinset
    exact (sum_le_sum fun i _ => len i).trans_eq (by simp)
  let q := M/n
  have room : q ≤ p := by
    simpa only [Nat.mul_div_cancel p hn] using (show M/n ≤ p*n/n from Nat.div_le_div_right cap)
  have enough : M ≤ 2*(q*n) := by
    have one : 1 ≤ q := Nat.div_pos (by omega) hn
    have bigger : n ≤ q*n := by simpa using Nat.mul_le_mul_right n one
    have := Nat.lt_div_mul_add (a := M) hn
    unfold q at *
    omega
  have existsPerm : ∃ r ≤ q, ∃ f : Fin r → Equiv.Perm (Fin n),
      (distinct = true → Function.Injective f) ∧ q ≤ 3*r := by
    by_cases d : distinct = true
    · have inj := ok.1 d
      have count := simple_count univ (univ.image paths) (by
        intro l hl
        obtain ⟨i,_,rfl⟩ := mem_image.mp hl
        exact ⟨(ok.2.1 i).2,fun _ _ => mem_univ _⟩)
      rw [card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at count
      let r := min q n.factorial
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := Equiv.Perm (Fin n))
        (by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; exact min_le_right _ _)
      exact ⟨r,min_le_left _ _,f,fun _ => f.injective,by unfold r; omega⟩
    · exact ⟨q,le_rfl,fun _ => Equiv.refl _,fun h => (d h).elim,by omega⟩
  obtain ⟨r,limit,f,inj,cost⟩ := existsPerm
  let clean (i : Fin r) := List.ofFn (f i)
  have len (i) : (clean i).length = n := List.length_ofFn
  have simple (i) : (clean i).Nodup := List.nodup_ofFn.mpr (f i).injective
  have distinctRows (d : distinct = true) : Function.Injective clean := by
    intro i j h
    exact inj d (Equiv.ext fun x => congrFun (List.ofFn_injective h) x)
  have legal : Legal half bound clean := by
    intro k hk
    apply Free.of_full
    intro W J _ S g m hm
    exact (low ⟨k,hk,by omega⟩).elim
  have size : mass clean = r*n := by simp [mass,len]
  have degree (v : Fin n) : (occurrences (fun i => (clean i).toFinset) v).card = r := by
    have all : occurrences (fun i => (clean i).toFinset) v = univ := by
      ext i
      exact iff_of_true (mem_occurrences.mpr (List.mem_toFinset.mpr
        (List.mem_ofFn.mpr ((f i).surjective v)))) (mem_univ _)
    rw [all,card_univ,Fintype.card_fin]
  refine ⟨n,le_rfl,r,limit.trans room,clean,⟨distinctRows,fun i =>
    ⟨List.length_pos_iff.mp (by rw [len]; exact hn),simple i⟩,legal⟩,?_,?_,
    outputAverageCaps_of_uniform clean simple degree len⟩
  · rw [size]
    have b := Nat.mul_le_mul_right n cost
    rw [Nat.mul_assoc] at b
    change M ≤ _
    omega
  · rw [size]
    exact (Nat.mul_le_mul_right n limit).trans (Nat.div_mul_le_self M n)

/-- The benchmark has the exact input counts. Cleaned witnesses respect
both upper budgets and the four factor-four bounds at their own means.
The same bound works at infinity by taking `bound := fun _ => True`. -/
theorem general (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Family distinct half bound paths) :
    ∃ M, Maximum distinct half bound n p M ∧ Clean distinct half bound n p M := by
  obtain ⟨M,top⟩ := attained feasible
  refine ⟨M,top,?_⟩
  obtain ⟨paths,ok,rfl⟩ := top.1
  by_cases two : ∃ k, bound k ∧ 2 ≤ k
  · exact clean_input hn hp two ok
  · exact vacuous hn hp two ok

abbrev through (k : ℕ) := fun d : ℕ => d = k

/-- Appendix A, with H evaluated on split-closed half systems. -/
theorem lemma23 (k : ℕ) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Family true true (through k) paths) :
    ∃ H, Maximum true true (through k) n p H ∧ Clean true true (through k) n p H :=
  general hn hp feasible

/-- Appendix B, with the approved β benchmark on split-closed full systems. -/
theorem lemma39 (k : ℕ) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Family true false (through k) paths) :
    ∃ β, Maximum true false (through k) n p β ∧ Clean true false (through k) n p β :=
  general hn hp feasible

/-- Indexed requests may repeat singleton rows. All positive budgets are feasible. -/
theorem indexed (half : Bool) (bound : ℕ → Prop) (hn : 0 < n) (hp : 0 < p) :
    ∃ M, Maximum false half bound n p M ∧ Clean false half bound n p M := by
  obtain ⟨paths,ok,_⟩ := singles (half := half) (bound := bound) (p := p) hn
  exact general hn hp ⟨paths,ok⟩

/-- The limiting estimates apply directly to the stronger input. This
uses the full arbitrary-local-order counting proofs including pruning. -/
theorem theorem38 {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000)) (hz : onlineCubic α = 0) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ K ≥ 1, ∀ (V : Type) [LinearOrder V] [Fintype V] (p : ℕ)
        (paths : Fin p → List V), (∀ i, (paths i).Nodup) → Free true 4 (Before paths) →
        let A := (2+α)/(3+α)
        let n : ℝ := Fintype.card V
        let e := ε (Fintype.card V)
        (∑ i, ((paths i).length:ℝ)) ≤ K*(n+n^(A+e)*(p:ℝ)^(2/(3+α))+n^(2-2*α+e)*(p:ℝ)^α+p) := by
  obtain ⟨ε,pos,lim,K,hK,h⟩ := theorem38_list_limit.{0} ha hz
  refine ⟨ε,pos,lim,K,hK,?_⟩
  intro V _ _ p paths simple legal
  exact h V p paths simple (Free.halfFree legal)

theorem theorem43 :
    ∃ B ≥ 1, ∀ (V : Type) [LinearOrder V] [Fintype V] (p : ℕ)
      (paths : Fin p → List V), (∀ i, (paths i).Nodup) → Free false 4 (Before paths) →
      (∑ i, ((paths i).length:ℝ)) ≤ offlineRate (1/Real.sqrt 2) (Fintype.card V) p * B := by
  obtain ⟨B,hB,h⟩ := theorem43_list_limit.{0}
  refine ⟨B,hB,?_⟩
  intro V _ _ p paths simple legal
  exact h V p paths simple (Free.ordinary legal)

end OnlineReachabilityPreservers.SplitClosed
