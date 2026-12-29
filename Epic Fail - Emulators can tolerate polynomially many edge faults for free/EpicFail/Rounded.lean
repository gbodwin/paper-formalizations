import EpicFail.Boundary

/-! Lemmas 4.4 and 4.7 with separately specified arm lengths i and j.
This handles both roundings of the middle edge when k = i+j+1 is even.
It makes no claim of a dispersion estimate for even k. -/
noncomputable section
namespace EpicFail.Rounded
open EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H J : Edges V} {B : Blocks V}
  {u v : V} {l t : List V} {r : Sym2 V → ℕ} {i j m q D : ℕ}

structure SCUM (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V)
    (i j : ℕ) (u v : V) (l t : List V) : Prop where
  left : l.length = i
  right : t.length = j
  simple : (l.reverse ++ u :: v :: t).Nodup
  middle : s(u,v) ∈ H
  earlier : ∀ e ∈ edges u l ++ edges v t, e ∈ H ∧ r e < r s(u,v)
  outward : chain B v (u :: l) ∧ chain B u (v :: t)

def Valid (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (i j : ℕ) (p : Record V) :=
  SCUM H r B i j (Three.ends p.1).1 (Three.ends p.1).2 p.2.1 p.2.2

section
variable {p q : Record V}

theorem line_inj (hp : Valid H r B i j p) (hq : Valid H r B i j q)
    (eq : line p = line q) : p = q := by
  obtain ⟨hl,hu,hv,ht⟩ := spine_inj eq (hp.left.trans hq.left.symm)
  have he : p.1 = q.1 := by
    exact (Three.spec p.1).symm.trans (by rw [hu,hv,Three.spec])
  cases p; cases q
  simp only at he hl ht
  subst_vars
  exact congrArg (Sigma.mk _) (Prod.ext hl ht)

end
def IsMeet (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (i j : ℕ) (P Q : List V) :=
  P ≠ Q ∧ ∃ u v w z p q c d, SCUM H r B i j u v p q ∧ SCUM H r B i j w z c d ∧
    p.getLastD u = c.getLastD w ∧ q.getLastD v = d.getLastD z ∧
    P = spine u v p q ∧ Q = spine w z c d

def Covers (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (i j : ℕ) (A : Meetings V) :=
  ∀ P Q, IsMeet H r B i j P Q → unordered P Q ∈ A

theorem expand {A : Meetings V} (cover : Covers H r B i j A) :
    ∃ S : Finset (List V × List V), S.card ≤ 8*A.card ∧
      ∀ P Q, IsMeet H r B i j P Q → (P,Q) ∈ S := by
  refine ⟨both A (fun a b => a.toFinset ×ˢ b.toFinset),?_,?_⟩
  · refine (two_bound _ _ (m := 2*2) ?_).trans (by apply le_of_eq; ring)
    intro a b _
    rw [Finset.card_product]
    have cap : ∀ e : Sym2 (List V), e.toFinset.card ≤ 2 := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
    exact Nat.mul_le_mul (cap _) (cap _)
  intro P Q hp
  apply two_mem (cover P Q hp)
  exact Finset.mem_product.mpr ⟨Sym2.mem_toFinset.mpr (by simp [undirected]),
    Sym2.mem_toFinset.mpr (by simp [undirected])⟩

variable [Fintype V]
def doubleArms (J : Edges V) (B : Blocks V) (u v : V) (i j : ℕ) :=
  (arms J B u (roots B u v) i).biUnion fun l =>
    (arms J B v (roots B u v ∪ l.toFinset) j).image (Prod.mk l)

theorem double_count {v : V} (dense : Dense J D) (bound : ∀ e ∈ J, (partners B e).card ≤ m)
    (he : s(u,v) ∈ J) (cap : 2*m+2 + (2*m+2)*(i+j) + q ≤ D) :
    q^(i+j) ≤ (doubleArms J B u v i j).card := by
  have hu : u ∈ vertices J := Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩
  have hv : v ∈ vertices J := Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩
  have hr : (roots B u v).card ≤ 2*m+2 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (forbid_bound (bound _ he)))))
  have eq : (2*m+2)*(i+j) = (2*m+1)*(i+j)+(i+j) := by ring
  have split : (2*m+1)*(i+j) = (2*m+1)*i+(2*m+1)*j := Nat.mul_add _ _ _
  have left : q^i ≤ (arms J B u (roots B u v) i).card := arm_count (F := roots B u v) (h := i) (q := q) dense bound hu (by omega)
  unfold doubleArms
  rw [Finset.card_biUnion, pow_add]
  · refine (Nat.mul_le_mul_right _ left).trans ?_
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro l hl
    rw [Finset.card_image_of_injective _ (by intro x y e; exact (Prod.mk.inj e).2)]
    have hlen := l.toFinset_card_le.trans (arm_length hl).le
    have le := Finset.card_union_le (roots B u v) l.toFinset
    apply arm_count dense bound hv
    omega
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro pair ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,heq⟩ := Finset.mem_image.mp hb
    exact ne (Prod.mk.inj heq).1.symm

theorem generated (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (sub : J ⊆ H) (mid : s(u,v) ∈ J) (latest : ∀ e ∈ J, r e ≤ r s(u,v))
    (hp : (l,t) ∈ doubleArms J B u v i j) : SCUM H r B i j u v l t := by
  obtain ⟨a,ha,hab⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨na,fa,ca,ia⟩ := arm_spec ha
  obtain ⟨nb,fb,cb,ib⟩ := arm_spec hb
  have uv : u ≠ v := by rintro rfl; exact simple _ (sub mid)
  simp only [roots,Finset.mem_insert,Finset.mem_union,List.mem_toFinset,not_or] at fa fb
  refine ⟨arm_length ha,arm_length hb,?_,sub mid,?_,?_⟩
  · rw [List.nodup_append,List.nodup_reverse]
    refine ⟨na,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨uv,fun hu => (fb u hu).1.1 rfl⟩,fun hv => (fb v hv).1.2.1 rfl,nb⟩
    · intro x hx y hy eq
      subst y
      have hx' := List.mem_reverse.mp hx
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (fa _ hx').1 rfl
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (fa _ hx').2.1 rfl
      exact (fb _ hy).2 hx'
  · intro e he
    have both : e ∈ J ∧ ∃ x ∈ e, x ≠ u ∧ x ≠ v := by
      rcases List.mem_append.mp he with h|h
      · obtain ⟨x,hx,xe⟩ := edges_end h
        exact ⟨ia e h,x,xe,(fa x hx).1,(fa x hx).2.1⟩
      · obtain ⟨x,hx,xe⟩ := edges_end h
        exact ⟨ib e h,x,xe,(fb x hx).1.1,(fb x hx).1.2.1⟩
    obtain ⟨hj,x,hx,xu,xv⟩ := both
    refine ⟨sub hj,lt_of_le_of_ne (latest e hj) ?_⟩
    intro eq
    rw [hi (sub hj) (sub mid) eq,Sym2.mem_iff] at hx
    exact hx.elim xu xv
  · rw [chain,chain,Sym2.eq_swap (a := v) (b := u)]
    exact ⟨⟨fun x hx => (fa x hx).2.2,ca⟩,fun x hx => (fb x hx).1.2.2,cb⟩


/-- Lemma 4.4 in terms of the degree threshold D and branching factor q.
Each index (e,l,t) determines one simple path with a fixed orientation of
its middle edge. No path is identified solely by its endpoints. -/
theorem counting (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (bound : ∀ e ∈ H, (partners B e).card ≤ m)
    (hd : 2*Fintype.card V*D ≤ H.card) (cap : 2*m+2 + (2*m+2)*(i+j) + q ≤ D) :
    ∃ P : Sym2 V → Finset (List V × List V),
      (∀ e ∈ H, ∀ p ∈ P e, SCUM H r B i j (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
      H.card*q^(i+j) ≤ 2 * ∑ e ∈ H, (P e).card := by
  classical
  have ex : ∀ e : Sym2 V, ∃ S : Finset (List V × List V),
      (∀ p ∈ S, SCUM H r B i j (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
      (e ∈ cores H r D → q^(i+j) ≤ S.card) := by
    intro e
    by_cases he : e ∈ cores H r D
    · obtain ⟨_,J,sub,hj,latest,dense⟩ := Finset.mem_filter.mp he
      have mid : s((Three.ends e).1,(Three.ends e).2) ∈ J := by rw [Three.spec]; exact hj
      refine ⟨doubleArms J B _ _ i j,?_,fun _ =>
        double_count dense (fun a ha => bound a (sub ha)) mid cap⟩
      rintro ⟨a,b⟩ hp
      exact generated simple hi sub mid (by rw [Three.spec]; exact latest) hp
    · exact ⟨∅,by simp [he]⟩
  choose P hP using ex
  refine ⟨P,fun e _ => (hP e).1,?_⟩
  refine (Nat.mul_le_mul_right _ (core_half r hd)).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have sub : cores H r D ⊆ H := Finset.filter_subset _ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun e he => (hP e).2 he

theorem all_collisions (S : Finset (Record V)) (valid : ∀ p ∈ S, Valid H r B i j p)
    {U : Meetings V} (cover : Covers H r B i j U) :
    collisions S endpoints ≤ 8*U.card := by
  obtain ⟨A,ha,all⟩ := expand cover
  have mem : ∀ p q, Valid H r B i j p → Valid H r B i j q → endpoints p = endpoints q →
      p ≠ q → (line p,line q) ∈ A := by
    intro p q hp hq eq ne
    apply all
    exact ⟨fun h => ne (line_inj hp hq h),_,_,_,_,_,_,_,_,hp,hq,
      congrArg Prod.fst eq,congrArg Prod.snd eq,rfl,rfl⟩
  let pairs := fun z => (S.filter fun p => endpoints p = z).offDiag
  have props : ∀ z, ∀ a ∈ pairs z, a.1 ∈ S ∧ a.2 ∈ S ∧ endpoints a.1 = z ∧
      endpoints a.2 = z ∧ a.1 ≠ a.2 := by
    intro z a h
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp h
    obtain ⟨h1,e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2,e2⟩ := Finset.mem_filter.mp h2
    exact ⟨h1,h2,e1,e2,ne⟩
  have dis : (↑(Finset.univ : Finset (V × V)) : Set (V × V)).PairwiseDisjoint pairs := by
    intro z _ w _ ne
    exact Finset.disjoint_left.mpr fun a hz hw =>
      ne ((props z a hz).2.2.1.symm.trans (props w a hw).2.2.1)
  have aux : ∀ a ∈ Finset.univ.biUnion pairs, Valid H r B i j a.1 ∧ Valid H r B i j a.2 ∧
      (line a.1,line a.2) ∈ A := by
    intro a h
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1,h2,e1,e2,ne⟩ := props z a hz
    exact ⟨valid _ h1,valid _ h2,mem _ _ (valid _ h1) (valid _ h2) (e1.trans e2.symm) ne⟩
  change (∑ z, (pairs z).card) ≤ _
  rw [← Finset.card_biUnion dis]
  refine (Finset.card_le_card_of_injOn (fun a => (line a.1,line a.2))
    (fun a hu => (aux a hu).2.2) ?_).trans ha
  intro a ha b hb eq
  exact Prod.ext (line_inj (aux a ha).1 (aux b hb).1 (Prod.mk.inj eq).1)
    (line_inj (aux a ha).2.1 (aux b hb).2.1 (Prod.mk.inj eq).2)

/-- Lemma 4.7 directly in terms of any upper cover of the unordered meets.
For a bound α n² on its size the second case gives q^(2k) ≤ 64 α n². -/
theorem lemma_four_seven (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (bound : ∀ e ∈ H, (partners B e).card ≤ m) (hd : 2*Fintype.card V*D ≤ H.card)
    (cap : 2*m+2+(2*m+2)*(i+j)+q ≤ D) (hn : 0 < Fintype.card V)
    {A : Meetings V} (cover : Covers H r B i j A) :
    q^(i+j+1) ≤ 4*Fintype.card V ∨ q^(2*(i+j+1)) ≤ 64*A.card := by
  obtain ⟨P,valid,low⟩ := counting simple hi bound hd cap
  have hc : collisions (H.sigma P) endpoints ≤ 8*A.card := by
    apply all_collisions _ _ cover
    intro p hp
    obtain ⟨he,hl⟩ := Finset.mem_sigma.mp hp
    exact valid _ he _ hl
  have up := second_moment (H.sigma P) endpoints
  rw [Fintype.card_prod,← sq] at up
  refine numeric_meets hn ?_ (up.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)))
  rw [← Finset.card_sigma] at low
  rw [pow_succ',← mul_assoc]
  refine (Nat.mul_le_mul_right _ (le_trans ?_ hd)).trans low
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (show q ≤ D by omega)).trans (by omega)

variable {f : ℕ}

theorem mean_branch (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (sparse : ∀ e ∈ H, (partners B e).card ≤ f) (hn : 0 < Fintype.card V) (i j : ℕ) :
    let n := Fintype.card V
    H.card < 4*n*((2*f+2)*(i+j+1)) ∨
    ∃ q : ℕ, 0 < q ∧ 2*H.card ≤ 16*n*q ∧
      (∃ P : Sym2 V → Finset (List V × List V),
        (∀ e ∈ H, ∀ p ∈ P e, SCUM H r B i j (Three.ends e).1 (Three.ends e).2 p.1 p.2) ∧
        n*q^(i+j+1) ≤ ∑ e ∈ H, (P e).card) ∧
      ∀ A, Covers H r B i j A → q^(i+j+1) ≤ 4*n ∨ q^(2*(i+j+1)) ≤ 64*A.card := by
  let n := Fintype.card V
  let q := H.card / (4*n)
  have pos : 0 < 4*n := by unfold n; omega
  apply or_iff_not_imp_left.mpr
  intro big
  have floor : (2*f+2)*(i+j+1) ≤ q := (Nat.le_div_iff_mul_le pos).mpr
    (by rw [mul_comm]; exact le_of_not_gt big)
  have hq : 0 < q := (by positivity : 0 < (2*f+2)*(i+j+1)).trans_le floor
  have hd : 2*n*(2*q) ≤ H.card := by
    rw [show 2*n*(2*q) = 4*n*q by ring]
    exact Nat.mul_div_le _ _
  have cap : 2*f+2+(2*f+2)*(i+j)+q ≤ 2*q := by rw [Nat.mul_succ] at floor; omega
  have up : H.card < 4*n*(q+1) := Nat.lt_mul_div_succ _ pos
  refine ⟨q,hq,?_,?_,fun _ cover => lemma_four_seven simple hi sparse hd cap hn cover⟩
  · have b := up.le.trans (Nat.mul_le_mul_left _ (show q+1 ≤ 2*q by omega))
    exact (Nat.mul_le_mul_left 2 b).trans (by unfold n; apply le_of_eq; ring)
  · obtain ⟨P,good,le⟩ := counting simple hi sparse hd cap
    refine ⟨P,good,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [pow_succ',← mul_assoc,← mul_assoc]
    have low : 2*n*q ≤ H.card :=
      (Nat.mul_le_mul_left _ (show q ≤ 2*q by omega)).trans hd
    exact (Nat.mul_le_mul_right _ low).trans le

/-- The even or odd comparison in Lemma 4.7, with denominators cleared.
The second arm may have one more or one fewer edge than the first. -/
theorem average_comparison (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (sparse : ∀ e ∈ H, (partners B e).card ≤ f) (hn : 0 < Fintype.card V)
    (large : 4*Fintype.card V*((2*f+2)*(i+j+1)) ≤ H.card)
    {A : Meetings V} (cover : Covers H r B i j A) {α : ℝ} (ha : 0 ≤ α)
    (upper : (A.card : ℝ) ≤ α*(Fintype.card V : ℝ)^2) :
    let n := (Fintype.card V : ℝ)
    let k := (↑(i+j+1 : ℕ) : ℝ)
    2*(H.card : ℝ) ≤ 128*n*(n^(1/k) + n^(1/k)*α^(1/(2*k))) := by
  let N := Fintype.card V
  let k := i+j+1
  have hk : 0 < k := by unfold k; omega
  obtain ⟨q,_,cap,_,meet⟩ := (mean_branch simple hi sparse hn i j).resolve_left large.not_gt
  have aux : (q:ℝ) ≤ 8*((N:ℝ)^(1/(k:ℝ)) + (N:ℝ)^(1/(k:ℝ))*α^(1/(2*(k:ℝ)))) := by
    rcases meet A cover with low|low
    · have le : (q:ℝ) ≤ 8*(N:ℝ)^(1/(k:ℝ)) := by
        apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
        rw [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
          Real.rpow_one]
        have num : 4 ≤ 8^k := (by decide : 4 ≤ (8:ℕ)).trans (Nat.le_self_pow hk.ne' _)
        exact_mod_cast low.trans (Nat.mul_le_mul_right _ num)
      exact le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
    · have le : (q:ℝ) ≤ 8*((N:ℝ)^(1/(k:ℝ))*α^(1/(2*(k:ℝ)))) := by
        apply le_of_pow_le_pow_left₀ (by omega : 2*k ≠ 0) (by positivity)
        rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N),
          ← Real.rpow_mul_natCast ha]
        have a : (1/(k:ℝ))*↑(2*k : ℕ) = ↑(2:ℕ) := by push_cast; field_simp
        have b : (1/(2*(k:ℝ)))*↑(2*k : ℕ) = 1 := by push_cast; field_simp
        rw [a,b,Real.rpow_natCast,Real.rpow_one]
        have num : (64:ℝ) ≤ 8^(2*k) := by
          exact_mod_cast (show 64 ≤ (8:ℕ)^(2*k) from
            Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) (show 2 ≤ 2*k by omega))
        have lt : (q:ℝ)^(2*k) ≤ 64*(A.card:ℝ) := by exact_mod_cast low
        exact lt.trans (mul_le_mul num (upper.trans (by rw [mul_comm]))
          (by positivity) (by positivity))
      exact le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num))
  have main : 2*(H.card : ℝ) ≤ 16*(N:ℝ)*q := by exact_mod_cast cap
  exact main.trans ((mul_le_mul_of_nonneg_left aux (by positivity : (0:ℝ) ≤ 16*N)).trans
    (by dsimp only [N,k]; apply le_of_eq; ring))

end EpicFail.Rounded
