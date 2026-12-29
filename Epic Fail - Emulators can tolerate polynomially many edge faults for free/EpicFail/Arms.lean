import EpicFail.Core

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] [Fintype V] {J : Edges V}
  {D q m h : ℕ} {u : V} {F : Finset V} {B : Blocks V}

def partners (B : Blocks V) (e : Sym2 V) :=
  Three.row B e ∪ (B.filter fun p => p.2 = e).image Prod.fst

def forbidden (B : Blocks V) (e : Sym2 V) :=
  (partners B e).biUnion Sym2.toFinset

def nbr (J : Edges V) (u : V) := Finset.univ.filter fun v => s(u,v) ∈ J

theorem degree_bound : (incident J u).card ≤ (nbr J u).card := by
  have sub : incident J u ⊆ (nbr J u).image (fun v => s(u,v)) := by
    intro e he
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨a,b⟩,rfl⟩ := Three.endpoints e
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [Sym2.eq_swap]; exact hm⟩,Sym2.eq_swap⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

omit [Fintype V] in
theorem forbid_bound {e : Sym2 V} (hm : (partners B e).card ≤ m) :
    (forbidden B e).card ≤ 2*m := by
  rw [mul_comm]
  refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right _ hm)
  intro a _
  obtain ⟨⟨x,y⟩,rfl⟩ := Three.endpoints a
  rw [Sym2.toFinset_mk_eq]
  exact Finset.card_le_two

def next (B : Blocks V) (u v : V) (F : Finset V) :=
  insert v (F ∪ forbidden B s(u,v))

/-- The list records the vertices after the start. A step forbids its new
vertex and every endpoint of a partner of that edge on all later steps. -/
def arms (J : Edges V) (B : Blocks V) (u : V) (F : Finset V) :
    ℕ → Finset (List V)
  | 0 => {[]}
  | h+1 => (nbr J u \ F).biUnion fun v =>
    (arms J B v (next B u v F) h).image (List.cons v)

theorem arm_count (dense : Dense J D) (bound : ∀ e ∈ J, (partners B e).card ≤ m)
    (hu : u ∈ vertices J) (cap : F.card + (2*m+1)*h + q ≤ D) :
    q^h ≤ (arms J B u F h).card := by
  induction h generalizing u F with
  | zero => simp [arms]
  | succ h ih =>
    rw [Nat.mul_succ] at cap
    let S := nbr J u \ F
    let A := fun v => (arms J B v (next B u v F) h).image (List.cons v)
    have size : q ≤ S.card := by
      have hd := (dense u hu).trans_le (degree_bound (J := J) (u := u))
      have le : (nbr J u).card ≤ S.card + F.card := Finset.card_le_card_sdiff_add_card
      omega
    have dis : (↑S : Set V).PairwiseDisjoint A := by
      intro x _ y _ ne
      apply Finset.disjoint_left.mpr
      intro l hx hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hy
      exact ne (List.cons.inj eq).1.symm
    rw [arms, Finset.card_biUnion dis,pow_succ,mul_comm]
    refine (Nat.mul_le_mul_right _ size).trans ?_
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v hv
    have he := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have vj : v ∈ vertices J :=
      Finset.mem_biUnion.mpr ⟨s(u,v),he,Sym2.mem_toFinset.mpr (by simp)⟩
    unfold A
    rw [Finset.card_image_of_injective _ (by intro a b eq; exact (List.cons.inj eq).2)]
    apply ih vj
    have le : (next B u v F).card ≤ F.card + 2*m + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (forbid_bound (bound _ he)) _)))
    omega


theorem arm_length {xs : List V} (hxs : xs ∈ arms J B u F h) : xs.length = h := by
  induction h generalizing xs u F with
  | zero => simp [arms] at hxs; simp [hxs]
  | succ h ih =>
    rw [arms] at hxs
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hxs
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
    simpa using ih hl

def roots (B : Blocks V) (u v : V) :=
  insert u (insert v (forbidden B s(u,v)))

def doubleArms (J : Edges V) (B : Blocks V) (u v : V) (h : ℕ) :=
  (arms J B u (roots B u v) h).biUnion fun l =>
    (arms J B v (roots B u v ∪ l.toFinset) h).image (Prod.mk l)

theorem double_count {v : V} (dense : Dense J D) (bound : ∀ e ∈ J, (partners B e).card ≤ m)
    (he : s(u,v) ∈ J) (cap : 2*m+2 + (2*m+2)*h + q ≤ D) :
    q^(2*h) ≤ (doubleArms J B u v h).card := by
  have hu : u ∈ vertices J := Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩
  have hv : v ∈ vertices J := Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩
  have hr : (roots B u v).card ≤ 2*m+2 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (forbid_bound (bound _ he)))))
  have eq : (2*m+2)*h = (2*m+1)*h+h := by ring
  have left := arm_count (F := roots B u v) (h := h) (q := q) dense bound hu (by omega)
  unfold doubleArms
  rw [Finset.card_biUnion, mul_comm 2 h,pow_mul,sq]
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

end EpicFail.Odd
