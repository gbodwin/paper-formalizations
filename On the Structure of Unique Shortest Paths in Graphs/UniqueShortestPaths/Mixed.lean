import UniqueShortestPaths.UndirectedShadow

/-! Dual routing for the undirected shadow construction. A charge which
vanishes on all nonnegative circulations is the difference of integral
potentials. One positive circulation can avoid finitely many charges. -/
noncomputable section
namespace UniqueShortestPaths.Transport
open scoped Classical
open Finset
variable {I D C : Type*} [Fintype D] {a b : D → I}

def Balanced (a b : D → I) (w : D → ℕ) := ∀ i, amount a w i = amount b w i

theorem Balanced.add {u v : D → ℕ} (hu : Balanced a b u) (hv : Balanced a b v) :
    Balanced a b (u+v) := fun i => by rw [amount_add,amount_add,hu,hv]

theorem Balanced.mul {u : D → ℕ} (hu : Balanced a b u) (k : ℕ) :
    Balanced a b (k • u) := by
  induction k with
  | zero => intro i; simp [amount]
  | succ k ih => rw [succ_nsmul]; exact ih.add hu

theorem potential (h : Irreducible a b) (i : I) (L : (D → ℕ) →+ ℤ)
    (hz : ∀ w, Balanced a b w → L w = 0) :
    ∃ t : I → ℤ, ∀ d, t (a d) - t (b d) = L (unit d) := by
  choose u hu using fun j => route a b h j i
  choose v hv using fun j => route a b h i j
  refine ⟨fun j => L (u j),fun d => ?_⟩
  have h₁ : Balanced a b (v (a d) + u (a d)) := by
    intro k
    rw [amount_add,amount_add]
    have := hu (a d) k
    have := hv (a d) k
    omega
  have h₂ : Balanced a b (v (a d) + unit d + u (b d)) := by
    intro k
    simp only [amount_add,amount_unit]
    have := hv (a d) k
    have := hu (b d) k
    omega
  have he := hz _ h₁
  have he' := hz _ h₂
  simp only [map_add] at he he'
  change L (u (a d)) - L (u (b d)) = L (unit d)
  linarith

theorem avoid (h : Irreducible a b) (L : C → (D → ℕ) →+ ℤ)
    (hn : ∀ c, ∃ w, Balanced a b w ∧ L c w ≠ 0) (s : Finset C) :
    ∃ w, Balanced a b w ∧ (∀ d, 0 < w d) ∧ ∀ c ∈ s, L c w ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨w,hp,hw⟩ := positive a b h
    exact ⟨w,hw,hp,by simp⟩
  | @insert c s _ ih =>
    obtain ⟨w,hw,hp,hs⟩ := ih
    by_cases hc : L c w = 0
    · obtain ⟨v,hv,hd⟩ := hn c
      let k := (∑ j ∈ s, (L j v).natAbs) + 1
      have hk : 0 < k := Nat.succ_pos _
      refine ⟨k • w + v,(hw.mul k).add hv,fun d => ?_,?_⟩
      · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        exact Nat.add_pos_left (Nat.mul_pos hk (hp d)) _
      intro j hj
      rw [map_add,map_nsmul]
      rcases mem_insert.mp hj with rfl|hj
      · simpa [hc] using hd
      intro eq
      have bound : (L j v).natAbs < k := Nat.lt_succ_of_le
        (single_le_sum (f := fun j => (L j v).natAbs) (fun _ _ => Nat.zero_le _) hj)
      have nz : 0 < (L j w).natAbs := Int.natAbs_pos.mpr (hs _ hj)
      have he : (k : ℤ) * L j w = -L j v := by simpa using eq_neg_of_add_eq_zero_left eq
      have ha := congrArg Int.natAbs he
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at ha
      exact (lt_of_lt_of_le bound (Nat.le_mul_of_pos_right _ nz)).ne ha.symm
    exact ⟨w,hw,hp,fun j hj => (mem_insert.mp hj).elim (fun he => he.symm ▸ hc) (hs j)⟩

end UniqueShortestPaths.Transport

end

/-! A minimal collection admits no proper nonempty subcollection
whose colorful sides dominate its gray sides arc by arc. -/
noncomputable section
namespace UniqueShortestPaths.Simplify
open scoped Classical
universe u
variable {I : Type u} {V : Type*} [Fintype I] {P Q : I → Path V}

def Tight (_b : Pairing P Q) :=
  ∀ A : Set I, A.Nonempty →
    total (fun i : A => Q i.val) ≤ total (fun i : A => P i.val) → ∀ i, i ∈ A

theorem Tight.irred {b : Pairing P Q} (h : Tight b) :
    Transport.Irreducible (fun d : Side P => d.1) (fun d => (b.matchSide d).1) :=
  fun A ha hb => h A ha (restrict_bound b A hb)

def enters (b : Pairing P Q) (A : Set I) (d : Side P) :=
  (b.matchSide d).1 ∈ A ∧ d.1 ∉ A

theorem cut_bound (b : Pairing P Q) (A : Set I)
    (h : ∀ d, enters b A d → (∃ s : Side P, s.1 ∈ A ∧ (b.matchSide s).1 ∉ A ∧
      label P s = label P d) ∧
      ∀ t, enters b A t → label P t = label P d → t = d) :
    total (fun i : A => Q i.val) ≤ total (fun i : A => P i.val) := by
  have pick (d : Side P) (hd : (b.matchSide d).1 ∈ A) :
      ∃ s : Side P, s.1 ∈ A ∧ label P s = label P d ∧
        (s = d ∨ ((b.matchSide s).1 ∉ A ∧ d.1 ∉ A)) := by
    by_cases hx : d.1 ∈ A
    · exact ⟨d,hx,rfl,.inl rfl⟩
    obtain ⟨s,hs,hy,he⟩ := (h d ⟨hd,hx⟩).1
    exact ⟨s,hs,he,.inr ⟨hy,hx⟩⟩
  choose k hk hl he using pick
  have kinj (d t : Side P) (hd : (b.matchSide d).1 ∈ A) (ht : (b.matchSide t).1 ∈ A)
      (eq : k d hd = k t ht) : d = t := by
    have lab := (hl d hd).symm.trans ((congrArg (label P) eq).trans (hl t ht))
    rcases he d hd with hx|hx
    · rcases he t ht with hy|hy
      · exact hx.symm.trans (eq.trans hy)
      exact (hy.1 ((eq.symm.trans hx).symm ▸ hd)).elim
    rcases he t ht with hy|hy
    · exact (hx.1 ((eq.trans hy).symm ▸ ht)).elim
    exact (h t ⟨ht,hy.2⟩).2 d ⟨hd,hx.2⟩ lab
  let L := fun i : A => P i.val
  let R := fun i : A => Q i.val
  let g (d : Side R) := b.matchSide.symm (Pairing.cutEquiv Q A d).val
  have hg (d : Side R) : (b.matchSide (g d)).1 ∈ A := by
    simp only [g,Equiv.apply_symm_apply]
    exact (Pairing.cutEquiv Q A d).property
  let j : Side R → Side L := fun d =>
    ⟨⟨(k (g d) (hg d)).1,hk (g d) (hg d)⟩,(k (g d) (hg d)).2⟩
  have hj : Function.Injective j := by
    intro d t eq
    apply (Pairing.cutEquiv Q A).injective
    apply Subtype.ext
    apply b.matchSide.symm.injective
    apply kinj (g d) (g t) (hg d) (hg t)
    exact congrArg (fun x => (Pairing.cutEquiv P A x).val) eq
  have lab (d : Side R) : label L (j d) = label R d := by
    refine (hl (g d) (hg d)).trans ?_
    rw [b.same]
    simp only [g,Equiv.apply_symm_apply]
    rfl
  intro e
  rw [value,value]
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective
    (fun d : {d : Side R // label R d = e.val} =>
      (⟨j d.val,(lab _).trans d.property⟩ : {d : Side L // label L d = e.val}))
    (fun _ _ eq => Subtype.ext (hj (congrArg Subtype.val eq))))

variable {W : Type*} {π : V → W} [Fintype V] [Nonempty I]

theorem tight_core (hs : ∀ i, ((P i).relabel π).Simple) (ha : admissible π P Q) :
    ∃ (J : Type u) (_ : Fintype J) (_ : Nonempty J) (k : J ↪ I) (R : J → Path V)
      (b : Pairing (P ∘ k) R),
      admissible π (P ∘ k) R ∧
      Tight b := by
  let F := {A : Set I | feasible π P A}
  have hF : F.Nonempty := ⟨_,I,inferInstance,inferInstance,Function.Embedding.refl _,Q,rfl,ha⟩
  obtain ⟨A,hh,hmin⟩ := F.toFinite.exists_minimal hF
  obtain ⟨J,_,_,k,Q',rfl,hQ⟩ := hh
  obtain ⟨R,hR,he⟩ := saturate (fun j => hs (k j)) hQ
  obtain ⟨m,hm⟩ := match_occurrences (P := P ∘ k) (Q := R)
    (fun j => Path.simple_proper (List.Nodup.of_map π (by
      rw [← Path.relabel_nodes]; exact hs (k j)))) (fun j => (hR.1 j).proper) he
  let b : Pairing (P ∘ k) R :=
    ⟨fun i => (hR.1 i).start.symm,fun i => (hR.1 i).finish.symm,m,hm⟩
  refine ⟨J,inferInstance,inferInstance,k,R,b,hR,?_⟩
  intro B hB hbound j
  let k' : B ↪ I := ⟨fun i => k i.val,k.injective.comp Subtype.val_injective⟩
  have hf : Set.range k' ∈ F :=
    ⟨B,inferInstance,hB.to_subtype,k',fun i => R i.val,rfl,
      ⟨fun i => ⟨(hR.1 i.val).start,(hR.1 i.val).finish,(hR.1 i.val).proper,(hR.1 i.val).different⟩,hbound,fun i => hR.2.2 i.val⟩⟩
  have sub : Set.range k' ⊆ Set.range k := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  obtain ⟨i,hi⟩ := hmin hf sub (Set.mem_range_self j)
  exact (k.injective (show k i.val = k j from hi)) ▸ i.property

end UniqueShortestPaths.Simplify
end

/-! Detect every alternative choice of occurrences, including a step
taken backwards. Cut a hypothetical potential at the prescribed face.
Each entering arc would have to be a forward choice, compensated by
the matching prescribed step leaving the cut. -/
noncomputable section
namespace UniqueShortestPaths.Mixed
open Finset Transport Simplify
open scoped Classical
variable {V I : Type*} {P Q : I → Path V} {i : I}

abbrev Steps (P : I → Path V) (i : I) := Fin (P i).sides.length
abbrev Choice (P : I → Path V) (i : I) := Steps P i → Side P × Bool

def Fits (i : I) (r : Choice P i) :=
  ∀ j, (if (r j).2 then (label P (r j).1).swap else label P (r j).1) = label P ⟨i,j⟩

def Exact (i : I) (r : Choice P i) := ∀ j, r j = (⟨i,j⟩,false)

def signed (r : Side P × Bool) (w : Side P → ℕ) : ℤ :=
  if r.2 then -(w r.1 : ℤ) else w r.1

def loss (i : I) (r : Choice P i) : (Side P → ℕ) →+ ℤ where
  toFun w := ∑ j : Steps P i, ((w ⟨i,j⟩ : ℤ) - signed (r j) w)
  map_zero' := by simp [signed]
  map_add' u v := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [signed,Pi.add_apply,Nat.cast_add]
    split <;> ring

theorem distinct (hs : (P i).Simple) {j k : Steps P i}
    (h : label P ⟨i,j⟩ = label P ⟨i,k⟩) : j = k := by
  have hin : Function.Injective (P i).corner :=
    List.nodup_ofFn.mp (by rw [Path.corner_list]; exact hs)
  change (P i).sides.get j = (P i).sides.get k at h
  rw [← Path.endpoints,← Path.endpoints] at h
  have hh := congrArg Fin.val (hin (Prod.mk.inj h).1)
  exact Fin.ext hh

variable {r : Choice P i}

theorem forward {d : Side P} (h : loss i r (unit d) < 0) :
    ∃ j, r j = (d,false) := by
  by_contra hn
  apply (not_le_of_gt h)
  change 0 ≤ ∑ j : Steps P i, (((unit d) ⟨i,j⟩ : ℤ) - signed (r j) (unit d))
  apply sum_nonneg
  intro j _
  apply sub_nonneg.mpr
  simp only [signed]
  split
  · omega
  · rename_i he
    have ne : (r j).1 ≠ d := fun eq => hn ⟨j,Prod.ext eq (by simpa using he)⟩
    simp [unit,ne]
    split <;> simp

theorem leaving (hs : (P i).Simple) (hf : Fits i r)
    (j : Steps P i) (hj : r j ≠ (⟨i,j⟩,false)) :
    0 < loss i r (unit ⟨i,j⟩) := by
  let d : Side P := ⟨i,j⟩
  have h (k) : signed (r k) (unit d) ≤ 0 := by
    unfold signed
    split
    · omega
    · rename_i he
      have hb : (r k).2 = false := by simpa using he
      have ne : (r k).1 ≠ d := by
        intro eq
        have lab := hf k
        rw [hb,eq] at lab
        have hkj : j = k := distinct hs (by simpa [d] using lab)
        rw [← hkj] at eq hb
        exact hj (Prod.ext eq hb)
      simp [unit,ne]
  change 0 < ∑ k : Steps P i, (((unit d) ⟨i,k⟩ : ℤ) - signed (r k) (unit d))
  apply sum_pos' (fun k _ => sub_nonneg.mpr ((h k).trans (by omega)))
  exact ⟨j,mem_univ _,sub_pos.mpr ((h j).trans_lt (by simp [unit,d]))⟩

variable [Fintype I] {b : Pairing P Q}

theorem separate (hb : Tight b) (hs : (P i).Simple) (hf : Fits i r) (hne : ¬ Exact i r) :
    ∃ w, Balanced (fun d : Side P => d.1) (fun d => (b.matchSide d).1) w ∧ loss i r w ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨t,ht⟩ := potential hb.irred i (loss i r) hn
  let A : Set I := {k | t i ≤ t k}
  have out (j : Steps P i) (hj : r j ≠ (⟨i,j⟩,false)) :
      (b.matchSide ⟨i,j⟩).1 ∉ A := by
    have h : 0 < t i - t (b.matchSide ⟨i,j⟩).1 := by
      rw [show t i - _ = _ from ht ⟨i,j⟩]
      exact leaving hs hf j hj
    exact not_le.mpr (sub_pos.mp h)
  have enter (d) (hd : enters b A d) : ∃ j, r j = (d,false) ∧ label P d = label P ⟨i,j⟩ := by
    have lt : t d.1 < t (b.matchSide d).1 := lt_of_lt_of_le (not_le.mp hd.2) hd.1
    obtain ⟨j,hj⟩ := forward (r := r) (d := d) (by rw [← ht]; exact sub_neg.mpr lt)
    exact ⟨j,hj,by simpa [hj] using hf j⟩
  have hi : i ∈ A := show t i ≤ t i from le_rfl
  have hall : ∀ k, k ∈ A := by
    apply hb A ⟨i,hi⟩
    apply cut_bound b
    intro d hd
    obtain ⟨j,hj,hl⟩ := enter d hd
    have hdiff : r j ≠ (⟨i,j⟩,false) := by
      intro eq
      have he := (Prod.mk.inj (hj.symm.trans eq)).1
      apply hd.2
      rw [he]
      exact hi
    refine ⟨⟨⟨i,j⟩,hi,out j hdiff,hl.symm⟩,?_⟩
    intro s hs' he
    obtain ⟨k,hk,hl'⟩ := enter s hs'
    have eq : k = j := distinct hs (hl'.symm.trans (he.trans hl))
    subst k
    exact (Prod.mk.inj (hk.symm.trans hj)).1
  unfold Exact at hne
  push Not at hne
  obtain ⟨j,hj⟩ := hne
  exact out j hj (hall _)

end UniqueShortestPaths.Mixed
end

noncomputable section
namespace UniqueShortestPaths.Mixed
open Finset Transport Simplify
open scoped Classical Fin.NatCast
variable {V I : Type*} {P Q : I → Path V} {i : I}

def lhs (i : I) (r : Choice P i) (w : Side P → ℕ) :=
  ∑ j : Steps P i, (w ⟨i,j⟩ + if (r j).2 then w (r j).1 else 0)
def rhs (i : I) (r : Choice P i) (w : Side P → ℕ) :=
  ∑ j : Steps P i, if (r j).2 then 0 else w (r j).1

theorem loss_formula (r : Choice P i) (w : Side P → ℕ) :
    loss i r w = (lhs i r w : ℤ) - rhs i r w := by
  simp only [loss,AddMonoidHom.coe_mk,ZeroHom.coe_mk,lhs,rhs,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [signed]
  split <;> simp

def Distinguishes (P : I → Path V) (w : Side P → ℕ) (n : ℕ) [NeZero n] :=
  ∀ i (r : Choice P i), Fits i r → (lhs i r w : Fin n) = (rhs i r w : Fin n) → Exact i r

variable [Fintype I]

theorem choose_heights {b : Pairing P Q} (hb : Tight b) (hs : ∀ i, (P i).Simple) :
    ∃ (w : Side P → ℕ) (n : ℕ) (_ : NeZero n),
      (∀ i, (∑ j, w ⟨i,j⟩) = ∑ j, w (b.matchSide.symm ⟨i,j⟩)) ∧
      Distinguishes P w n := by
  let C := {x : Σ k, Choice P k // Fits x.1 x.2 ∧ ¬ Exact x.1 x.2}
  let L : C → (Side P → ℕ) →+ ℤ := fun x => loss x.val.1 x.val.2
  obtain ⟨w,hw,_,hd⟩ := avoid hb.irred L (fun x => separate hb (hs x.val.1)
    x.property.1 x.property.2) univ
  let bound (x : C) := lhs x.val.1 x.val.2 w + rhs x.val.1 x.val.2 w
  let n := (∑ x, bound x) + 1
  let _ : NeZero n := ⟨Nat.succ_ne_zero _⟩
  refine ⟨w,n,inferInstance,?_,?_⟩
  · have group (R : I → Path V) (v : Side R → ℕ) (i : I) :
        amount (fun d : Side R => d.1) v i = ∑ j, v ⟨i,j⟩ := by
      unfold amount
      rw [Fintype.sum_sigma]
      rw [sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    intro i
    rw [← group P w i,hw,← group Q (fun d => w (b.matchSide.symm d)) i]
    unfold amount
    exact Fintype.sum_equiv b.matchSide _ _ (by intro d; simp)
  intro i r hf he
  by_contra hn
  let c : C := ⟨⟨i,r⟩,hf,hn⟩
  have h : lhs i r w + rhs i r w < n :=
    Nat.lt_succ_of_le (single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (mem_univ c))
  have eq := congrArg Fin.val he
  change lhs i r w % n = rhs i r w % n at eq
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  apply hd c (mem_univ _)
  change loss i r w = 0
  rw [loss_formula,eq,sub_self]

end UniqueShortestPaths.Mixed
end

/-! Read a competing walk on cyclic sheets. A reversed occurrence
subtracts its sheet increment. Telescoping therefore compares the
two natural totals modulo the sheet count. -/
noncomputable section
namespace UniqueShortestPaths.Mixed
open Finset
open scoped Classical Fin.NatCast
variable {V I U : Type*} {P : I → Path V} {w : Side P → ℕ}
    {n : ℕ} [NeZero n] {i : I}

structure Track (P : I → Path V) (w : Side P → ℕ) (n : ℕ) [NeZero n] (U : Type*) where
  x : U → V
  y : U → Fin n
  step : Side P → U → U → Prop
  over : ∀ {d a b}, step d a b → label P d = (x a,x b)
  inc : ∀ {d a b}, step d a b → y b = y a + ↑(w d)
  next : ∀ {d a b c}, step d a b → step d a c → b = c

namespace Track
variable (T : Track P w n U)

def uses (a b : U) (r : Side P × Bool) := if r.2 then T.step r.1 b a else T.step r.1 a b

def follows (i : I) (p : Fin ((P i).sides.length+1) → U) :=
  ∀ j : Steps P i, T.step ⟨i,j⟩ (p j.castSucc) (p j.succ)

theorem sum_inc {m : ℕ} (u : Fin (m+1) → Fin n) :
    (∑ j : Fin m, (u j.succ - u j.castSucc)) = u (Fin.last m) - u 0 := by
  have h := (Fin.sum_univ_succ u).symm.trans (Fin.sum_univ_castSucc u)
  rw [sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using h

theorem unique (hd : Distinguishes P w n)
    {p q : Fin ((P i).sides.length+1) → U} (hp : T.follows i p)
    (hx : ∀ k, T.x (p k) = T.x (q k))
    (ha : p 0 = q 0) (hb : p (Fin.last _) = q (Fin.last _))
    (hq : ∀ j : Steps P i, ∃ s, T.uses (q j.castSucc) (q j.succ) s) : p = q := by
  choose r hr using hq
  have hf : Fits i r := by
    intro j
    rw [T.over (hp j),hx,hx]
    have hh := hr j
    unfold uses at hh
    split at hh
    · rename_i e
      simp [e,T.over hh]
    · rename_i e
      simp [e,T.over hh]
  have htotal : (lhs i r w : Fin n) = (rhs i r w : Fin n) := by
    have ht : (∑ j : Steps P i, (T.y (p j.succ) - T.y (p j.castSucc))) =
        ∑ j : Steps P i, (T.y (q j.succ) - T.y (q j.castSucc)) := by
      refine (sum_inc (T.y ∘ p)).trans (Eq.trans ?_ (sum_inc (T.y ∘ q)).symm)
      simp [ha,hb]
    have hz := sub_eq_zero.mpr ht
    rw [← sum_sub_distrib] at hz
    apply sub_eq_zero.mp
    have castsum (f : Steps P i → ℕ) (s : Finset (Steps P i)) :
        ((∑ j ∈ s, f j : ℕ) : Fin n) = ∑ j ∈ s, (f j : Fin n) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha,sum_insert ha,Nat.cast_add,ih]
    rw [lhs,rhs,castsum,castsum,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) hz
    intro j _
    have hh := hr j
    rw [T.inc (hp j)]
    unfold uses at hh
    split at hh
    · rename_i e
      simp only [e,ite_true,Nat.cast_add,Nat.cast_zero,T.inc hh]
      abel
    · rename_i e
      simp only [e,T.inc hh]
      abel
  have he := hd i r hf htotal
  funext k
  induction k using Fin.induction with
  | zero => exact ha
  | succ j ih =>
    have hh := hr j
    rw [he j] at hh
    have h : T.step ⟨i,j⟩ (q j.castSucc) (q j.succ) := hh
    rw [← ih] at h
    exact T.next (hp j) h

theorem word (hd : Distinguishes P w n)
    {p : Fin ((P i).sides.length+1) → U} (hp : T.follows i p)
    {q : List U} (hx : (List.ofFn p).map T.x = q.map T.x)
    (ha : q.head? = (List.ofFn p).head?) (hb : q.getLast? = (List.ofFn p).getLast?)
    (hq : q.IsChain (fun a b => ∃ s, T.uses a b s)) : List.ofFn p = q := by
  have hl : q.length = (P i).sides.length+1 := by simpa using congrArg List.length hx.symm
  let z := fun j : Fin ((P i).sides.length+1) => q.get (j.cast hl.symm)
  have hz : List.ofFn z = q := by
    apply List.ext_getElem
    · simp [hl]
    intros
    rw [List.getElem_ofFn]; rfl
  rw [← hz] at ha hb hq hx ⊢
  rw [List.map_ofFn,List.map_ofFn] at hx
  have he := List.ofFn_injective hx
  rw [← Path.tabulate_nodes,← Path.tabulate_nodes,(Shadow.ends _).1,(Shadow.ends _).1,
    Path.tabulate_start,Path.tabulate_start] at ha
  rw [← Path.tabulate_nodes,← Path.tabulate_nodes,(Shadow.ends _).2,(Shadow.ends _).2,
    Path.tabulate_finish,Path.tabulate_finish] at hb
  apply congrArg List.ofFn
  apply T.unique hd hp (fun k => congrFun he k) (Option.some.inj ha.symm) (Option.some.inj hb.symm)
  intro j
  have hh := List.isChain_iff_getElem.mp hq j.val (by simp)
  simp only [List.getElem_ofFn] at hh
  exact hh

end Track
end UniqueShortestPaths.Mixed
end


noncomputable section
namespace UniqueShortestPaths.Mixed
open List Set
open scoped Classical
variable {V I U K J : Type*} {P : I → Path V} {w : Side P → ℕ}
    {n : ℕ} [NeZero n] {R : J → Path V} {A : K → Path U}

theorem sat_adj {a b : U} (h : AdjacentIn (saturate (range A)) a b) :
    AdjacentIn (range A) a b ∨ AdjacentIn (range A) b a := by
  obtain ⟨p,hp,hs⟩ := h
  rcases hp with hp|hp
  · exact .inl ⟨_,hp,hs⟩
  exact .inr ⟨_,hp,by simpa using hs.reverse⟩

theorem flip_adj {T : Set (Path U)} {a b : U} (h : AdjacentIn (saturate T) a b) :
    AdjacentIn (saturate T) b a := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p.reverse,(saturate_reverse _ _).mpr hp,by simpa using hs.reverse⟩

theorem Track.safe (T : Track P w n U) (hd : Distinguishes P w n)
    (hr : ∀ j, (R j).Simple) (hc : Consistent R)
    (hover : ∀ p ∈ saturate (range A), p.relabel T.x ∈ range R)
    (face : ∀ k, ∃ (i : I) (p : Fin ((P i).sides.length+1) → U),
      (A k).nodes = List.ofFn p ∧ T.follows i p)
    (edge : ∀ a b, AdjacentIn (range A) a b → ∃ s, T.step s a b) :
    ShadowSafe (saturate (range A)) R T.x := by
  have chain {l : List U} (hl : l.IsChain (AdjacentIn (saturate (range A)))) :
      l.IsChain (fun a b => ∃ s, T.uses a b s) := by
    apply hl.imp
    intro a b hab
    rcases sat_adj hab with h|h
    · obtain ⟨d,hd⟩ := edge a b h
      exact ⟨(d,false),hd⟩
    obtain ⟨d,hd⟩ := edge b a h
    exact ⟨(d,true),hd⟩
  have eq (k) (l : List U) (he : (A k).nodes.map T.x = l.map T.x)
      (ha : l.head? = (A k).nodes.head?) (hb : l.getLast? = (A k).nodes.getLast?)
      (hl : l.IsChain (AdjacentIn (saturate (range A)))) : (A k).nodes = l := by
    obtain ⟨i,p,hp,hf⟩ := face k
    rw [hp] at he ha hb ⊢
    exact T.word hd hf he ha hb (chain hl)
  intro p hp l hx hy hl
  have h := Shadow.identity_safe hr hc
  have hi := hover p hp
  have hm : (l.map T.x).IsChain (AdjacentIn (range R)) := by
    rw [List.isChain_map]
    apply hl.imp
    rintro a b ⟨q,hq,he⟩
    exact ⟨_,hover _ hq,by simpa using he.map T.x⟩
  constructor
  · intro hs
    have he := (h _ hi (l.map T.x) (by simp [hx]) (by simp [hy]) hm).mp
      (by simpa [InShadow] using hs)
    rw [Path.relabel_nodes] at he
    rcases hp with ⟨k,rfl⟩|⟨k,hk⟩
    · exact eq k l he hx hy hl
    have hrev : l.reverse.IsChain (AdjacentIn (saturate (range A))) :=
      List.isChain_reverse.mpr (hl.imp fun _ _ => flip_adj)
    have h' := eq k l.reverse (by simp [hk,List.map_reverse,he])
      (by simp [hk,hy]) (by simp [hk,hx]) hrev
    simpa [hk] using congrArg List.reverse h'
  rintro rfl
  obtain ⟨j,hj⟩ := hi
  exact ⟨j,by simp [hj]⟩

end UniqueShortestPaths.Mixed
end


/-! The corners of a selected component retain the base occurrence and
initial sheet. Together these determine the outgoing side even after
the quotient by the corner permutation. -/
noncomputable section
namespace UniqueShortestPaths.Mixed
open scoped Classical Fin.NatCast
open Sheets
variable {I V : Type*} [Fintype I] {P : I → Path V} {w : Side P → ℕ}
    {n : ℕ} [NeZero n] {A : Set (I × Fin n)}

def family (w : Side P → ℕ) (A : Set (I × Fin n)) : A → Path (V × Fin n) :=
  fun k => lifted w k.val

omit [Fintype I] in
theorem length (w : Side P → ℕ) (k : A) :
    (family w A k).sides.length = (P k.val.1).sides.length :=
  Path.slots (fun j => mark w ⟨k.val,j⟩)

variable {B : A → Path (V × Fin n)} (b : Pairing (family w A) B)

def point (k : A) (j : Fin ((P k.val.1).sides.length + 1)) :=
  b.left ⟨k,j.cast (congrArg Nat.succ (length w k).symm)⟩

theorem coord (k : A) (j : Fin ((P k.val.1).sides.length + 1)) :
    b.project (point b k j) =
      ((P k.val.1).corner j,k.val.2 + ↑(height (fun t => w ⟨k.val.1,t⟩) j)) := by
  change (Path.tabulate (fun l => mark w ⟨k.val,l⟩)).corner (j.cast (congrArg Nat.succ (length w k).symm)) = _
  rw [Path.at_slot]
  rfl

omit [Fintype I] in
theorem word (k : A) : (readFaces _ b.left k).nodes = List.ofFn (point b k) := by
  rw [readFaces,Path.tabulate_nodes]
  apply List.ext_getElem
  · simp only [List.length_ofFn,length]
  intros
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rfl

def goes (d : Side P) (a z : b.Vertex) :=
  ∃ (k : A) (j : Steps P k.val.1), d = ⟨k.val.1,j⟩ ∧
    a = point b k j.castSucc ∧ z = point b k j.succ

omit [Fintype I] in
theorem follows_side {a z : b.Vertex} (h : AdjacentIn (Set.range (readFaces _ b.left)) a z) :
    ∃ d, goes b d a z := by
  obtain ⟨t,ht⟩ := side_position h
  obtain ⟨⟨k,j⟩,rfl⟩ := (readSides _ b.left).surjective t
  rw [read_label,foot_ordinary,tip_ordinary] at ht
  let l := j.cast (length w k)
  exact ⟨_,k,l,rfl,(Prod.mk.inj ht).1.symm,(Prod.mk.inj ht).2.symm⟩

theorem deterministic {d : Side P} {a y z : b.Vertex}
    (h : goes b d a y) (h' : goes b d a z) : y = z := by
  obtain ⟨⟨⟨i,s⟩,hs⟩,j,rfl,rfl,rfl⟩ := h
  obtain ⟨⟨⟨k,t⟩,ht⟩,l,eq,he,rfl⟩ := h'
  change (⟨i,j⟩ : Side P) = ⟨k,l⟩ at eq
  cases eq
  have hh := congrArg (fun a => (b.project a).2) he
  simp only [coord] at hh
  have eq : s = t := add_right_cancel hh
  subst t
  rfl

def track : Track P w n b.Vertex where
  x := Prod.fst ∘ b.project
  y := Prod.snd ∘ b.project
  step := goes b
  over := by
    rintro _ _ _ ⟨k,j,rfl,rfl,rfl⟩
    rw [Function.comp_apply,Function.comp_apply,coord,coord]
    exact (Path.endpoints _ _).symm
  inc := by
    rintro _ _ _ ⟨k,j,rfl,rfl,rfl⟩
    simp only [Function.comp_apply,coord,Sheets.next,Nat.cast_add,add_assoc]
  next := deterministic b

theorem projected (k : A) :
    (readFaces _ b.left k).relabel (Prod.fst ∘ b.project) = P k.val.1 := by
  rw [Simplify.compose,b.left_image]
  exact Sheets.image w k.val

end UniqueShortestPaths.Mixed
end


/-! The full undirected shadow criterion. We need a connected component,
with different colors as reversal classes. No orientation condition is
imposed on the competing walks in that component. -/
noncomputable section
namespace UniqueShortestPaths
open Set Surface
open scoped Classical
universe u v t
variable {I : Type u} {V : Type v} {J : Type t}
    [Fintype I] [Fintype V] {R : I → Path V}

namespace Mixed

omit [Fintype I] [Fintype V] in
theorem orientation_closed {p q : Path V} (h : p ∈ range (both R)) (he : q = p.reverse) :
    q ∈ range (both R) := by
  rw [← saturate_range] at h ⊢
  rw [he,saturate_reverse]
  exact h

omit [Fintype I] [Fintype V] in
theorem realize [Fintype J] [Nonempty J] {P Q : J → Path V}
    (b : Pairing P Q) (h : Simplify.Tight b)
    (hs : ∀ j, (both R j).Simple) (hc : Consistent (both R))
    (hi : range P ⊆ range (both R)) (ho : ∀ i, Q i ∉ range (both R)) :
    ∃ (n : ℕ) (g : Gluing.{t,v} (V × Fin n)) (f : g.Vertices → V),
      saturate (range g.colorful) ≠ saturate (range g.gray) ∧ UShadowSafe g.colorful R f := by
  have hp (j) : (P j).Simple := by
    obtain ⟨i,he⟩ := hi (mem_range_self j)
    exact he ▸ hs i
  obtain ⟨w,n,inst,he,hd⟩ := choose_heights h hp
  let c := Sheets.liftPair (n := n) b w he
  obtain ⟨A,ha,hn,connected⟩ := c.component
  let g : Gluing.{t,v} (V × Fin n) := ⟨A,inferInstance,hn.to_subtype,family w A,
    family (w ∘ b.matchSide.symm) A,c.restrict A ha,connected⟩
  let f : g.Vertices → V := Prod.fst ∘ g.pairing.project
  have over (p : Path g.Vertices) (hp : p ∈ saturate (range g.colorful)) :
      p.relabel f ∈ range (both R) := by
    have aux (k : A) : (g.colorful k).relabel f ∈ range (both R) := by
      have hh : (g.colorful k).relabel f = P k.val.1 := projected (c.restrict A ha) k
      rw [hh]; exact hi (mem_range_self _)
    rcases hp with ⟨k,rfl⟩|⟨k,hk⟩
    · exact aux k
    exact orientation_closed (aux k) (Path.nodes_inj (by simp [hk]))
  refine ⟨n,g,f,?_,?_⟩
  · intro eq
    obtain ⟨k⟩ := hn.to_subtype
    have hk := over (g.gray k) (eq.symm ▸ (show g.gray k ∈ saturate (range g.gray)
      from .inl (mem_range_self k)))
    have hgray : (g.gray k).relabel f = Q k.val.1 := by
      unfold f Gluing.gray
      rw [Simplify.compose,g.pairing.right_image]
      exact Sheets.image (w ∘ b.matchSide.symm) k.val
    rw [hgray] at hk
    exact ho _ hk
  let d := c.restrict A ha
  apply (track d).safe (A := g.colorful) hd hs hc over
  · intro k
    change A at k
    exact ⟨k.val.1,point d k,word d k,fun j => ⟨k,j,rfl,rfl,rfl⟩⟩
  exact fun _ _ h => follows_side d h

theorem construct (hs : ∀ j, (both R j).Simple) (hc : Consistent (both R))
    (hn : ¬ Strong (both R)) :
    ∃ (n : ℕ) (g : Gluing.{max u v,v} (V × Fin n)) (f : g.Vertices → V),
      saturate (range g.colorful) ≠ saturate (range g.gray) ∧ UShadowSafe g.colorful R f := by
  obtain ⟨a,hp,hq⟩ := sew_witness hs hc hn
  have hP (i : a.Faces) : ((a.P i).relabel id).Simple := by
    obtain ⟨j,hj⟩ := hp (mem_range_self i)
    rw [Path.relabel_id,← hj]
    exact hs j
  have hd (i) : (a.Q i).relabel id ≠ (a.P i).relabel id := by
    rw [Path.relabel_id,Path.relabel_id]
    intro eq
    exact hq i (hp ⟨i,eq.symm⟩)
  obtain ⟨K,_,_,k,B,b,hB,ht⟩ := Simplify.tight_core hP (Simplify.valid a.pairing hP hd)
  have hin : range (a.P ∘ k) ⊆ range (both R) := by
    rintro _ ⟨j,rfl⟩
    exact hp ⟨k j,rfl⟩
  have him : imagePaths (a.P ∘ k) id ⊆ range (both R) := by
    simpa only [imagePaths,Path.relabel_id] using hin
  apply realize b ht hs hc hin
  intro j
  simpa only [Path.relabel_id] using (Simplify.gray b hs hc him hB.2.2 j).2

end Mixed

theorem undirected_4_6 (R : I → Path V) :
    UndirectedStrong R ↔ (∀ i, (R i).Simple) ∧ Consistent (both R) ∧
      AvoidsUShadows.{u,v,max u v} R := by
  refine ⟨undirected_4_6_forward R,?_⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  have hbs : ∀ j, (both R j).Simple := by
    rintro ⟨_|_,i⟩
    · exact hs i
    exact (Path.simple_reverse _).mpr (hs i)
  obtain ⟨n,g,f,hd,hf⟩ := Mixed.construct hbs hc (mt (corollary_1_15 R).mpr hn)
  have h := g.ordered_surface
  have ho := g.cells.recover h
  exact ha g.Faces g.Vertices (Dart g.P) g.Space _ _ (g.cells.asDecomposition h.1)
    ⟨_,_,ho.2⟩ hd f hf

theorem undirected_4_6_minimal (R : I → Path V) :
    UndirectedStrong R ↔ (∀ i, (R i).Simple) ∧ Consistent (both R) ∧
      ∀ (J U E X : Type (max u v)) [TopologicalSpace X] (A B : J → Path U)
        (d : Decomposition J U E X), d.Unoriented A B → saturate (range A) ≠ saturate (range B) →
        ¬ USmaller.{max u v,max u v} (range A) →
        ∀ f : U → V, ¬ UShadowSafe A R f := by
  rw [undirected_4_6]
  refine and_congr_right fun hs => and_congr_right fun hc => ?_
  constructor
  · exact fun ha J U E X _ A B d ho hd _ f => ha J U E X A B d ho hd f
  intro ha
  by_contra h
  obtain ⟨J,U,E,X,inst,A,B,d,f,ho,hd,hf,hm⟩ := minimal_u_shadow hs hc h
  exact ha J U E X A B d ho hd hm f hf

end UniqueShortestPaths
end
