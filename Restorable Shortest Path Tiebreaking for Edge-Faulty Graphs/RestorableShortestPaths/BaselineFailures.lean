import RestorableShortestPaths.CoreApplications

/-!
# Counting final arcs for failures internal to the baseline

Independent reviewer proof, adopted from BaseFailures.lean (SHA-256
5193e0837d5f4cf165bb428e558d28bac9ae425be3b649fc1105168a076cf0d6).

A variant of Gupta–Khan (arXiv:1704.06907), §5.1.  The baseline is the union
of the vertices of fault-free selected paths from S to a fixed t.  All failed
edges here are required to have both endpoints in the baseline.  They need
not be baseline edges, and there is no restriction on their number.
-/
namespace RestorableShortestPaths.InternalFaults

universe u v
variable {V : Type u} {W : Type v} {G H : Graph V} {s t x y : V}
  {p q F : Route V} {B : V → Prop} {π : Scheme V} {S : Finset V} {L : Nat}

def baseline (π : Scheme V) (S : Finset V) (t x : V) : Prop :=
  ∃ s ∈ S, x ∈ vertices t (π s t)

def inside (B : V → Prop) (F : Route V) : Prop :=
  ∀ e ∈ F, B e.1 ∧ B e.2

def trimmed (G : Graph V) (B : V → Prop) : Graph V where
  adj x y := G.adj x y ∧ ¬(B x ∧ B y)
  symm := fun h => ⟨G.symm h.1, fun k => h.2 k.symm⟩
  loopless := fun h => G.loopless h.1

theorem sub (hF : inside B F) : Subgraph (trimmed G B) (G.without F) := by
  intro x y h
  refine (Graph.without_adj F).mpr ⟨h.1, ?_⟩
  rintro ⟨a,b⟩ hm he
  have hab : B a ∧ B b := hF _ hm
  apply h.2
  rcases he with he | he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hab
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hab.symm

private theorem suffix_ends (he : Ends (p ++ q) x t) (hq : q ≠ []) : Ends q x t := by
  unfold Ends at he ⊢
  rw [← List.getLast?_eq_some_iff] at he ⊢
  rwa [List.getLast?_append_of_ne_nil _ hq] at he

variable [Lean.Grind.AddCommMonoid W] [LE W] {w : Arc V → W}

theorem restrict (hp : Opt G w s t p) (h : Subgraph H G) (hw : Walk H s t p) :
    Opt H w s t p :=
  ⟨⟨hw,fun _ hr => hp.shortest.min _ (hr.mono h)⟩,fun _ hr => hp.min _ (hr.mono h),
    fun _ hr => hp.unique _ (hr.mono h)⟩

variable [Std.IsPreorder W] [Lean.Grind.OrderedAdd W]

/-- After the last internal edge, the surviving suffix is optimal in a
single graph independent of the faults. -/
theorem last_exit (hF : inside B F) (hs : B s) (hx : ¬ B x)
    (hp : Opt (G.without F) w s t p) (he : Ends p x t) :
    ∃ a q, B a ∧ Opt (trimmed G B) w a t q ∧ Ends q x t := by
  induction hn : p.length using Nat.strong_induction_on generalizing s p with
  | h n ih =>
  by_cases h : ∀ e ∈ p, ¬(B e.1 ∧ B e.2)
  · refine ⟨s,p,hs,restrict hp (sub hF) (hp.shortest.walk.transfer ?_),he⟩
    exact fun e hm => ⟨G.without_sub F (hp.shortest.walk.mem_adj hm),h e hm⟩
  push Not at h
  obtain ⟨⟨a,b⟩,hm,ha,hb⟩ := h
  obtain ⟨l,r,rfl,hl,hadj,hr⟩ := hp.shortest.walk.cutArc hm
  have hne : r ≠ [] := by
    rintro rfl
    have hlast : (x,t) = (a,b) := by
      obtain ⟨d,he⟩ := he
      have := List.append_inj_right' he (by simp)
      simpa using this.symm
    exact hx ((Prod.mk.inj hlast).1.symm ▸ ha)
  rw [show l ++ (a,b) :: r = (l ++ [(a,b)]) ++ r by simp] at hp he
  apply ih r.length _ hb (hp.right (hl.append (.single hadj)) hr) (suffix_ends he hne) rfl
  simp at hn
  omega

section Fibers

variable [Fintype V]

/-- Tails from which a unique optimum into t uses final arc (x,t). -/
noncomputable def fiber (H : Graph V) (w : Arc V → W) (t x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun a => ∃ q, Opt H w a t q ∧ Ends q x t

omit [Std.IsPreorder W] [Lean.Grind.OrderedAdd W] in
theorem mem_fiber :
    s ∈ fiber H w t x ↔ ∃ q, Opt H w s t q ∧ Ends q x t := by
  classical
  simp [fiber]

omit [Std.IsPreorder W] [Lean.Grind.OrderedAdd W] in
theorem disjoint_fibers (hne : x ≠ y) : Disjoint (fiber H w t x) (fiber H w t y) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨p,hp,he⟩ := mem_fiber.mp ha
  obtain ⟨q,hq,hf⟩ := mem_fiber.mp hb
  rw [hp.eq hq] at he
  exact hne (he.unique hf)

/-- Every nonterminal vertex of a path belongs to its final arc's fiber. -/
theorem length_le_fiber [DecidableEq V] (hp : Opt H w s t p) (he : Ends p x t) :
    p.length ≤ (fiber H w t x).card := by
  have hnodup : (p.map Prod.fst).Nodup := (List.nodup_append.mp hp.shortest.simple).1
  have hsub : (p.map Prod.fst).toFinset ⊆ fiber H w t x := by
    intro z hz
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨l,r,rfl,hl,hadj,hr⟩ := hp.shortest.walk.cutArc hm
    exact mem_fiber.mpr ⟨_,hp.right hl (.cons hadj hr),suffix_ends he (by simp)⟩
  simpa [List.toFinset_card_of_nodup hnodup] using Finset.card_le_card hsub

end Fibers

section Near

variable [DecidableEq V]

def near (π : Scheme V) (S : Finset V) (t : V) (L : Nat) : Finset V :=
  S.biUnion fun s => (((π s t).drop ((π s t).length-L)).map Prod.fst).toFinset

theorem near_card :
    (near π S t L).card ≤ S.card * L := by
  unfold near
  apply Finset.card_biUnion_le.trans
  rw [← Finset.sum_const_nat (s := S) (m := L) (f := fun _ => L) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro a _
  apply (List.toFinset_card_le _).trans
  simp only [List.length_map,List.length_drop]
  omega

theorem near_mem (hπ : Tiebreaking G π) (hb : baseline π S t s)
    (hne : s ≠ t) (hp : Walk G s t p) (hlen : p.length ≤ L) :
    s ∈ near π S t L := by
  obtain ⟨a,ha,hmem⟩ := hb
  simp only [vertices,List.mem_append,List.mem_singleton,hne,or_false] at hmem
  obtain ⟨⟨u,v⟩,hm,hu⟩ := List.mem_map.mp hmem
  change u = s at hu
  subst u
  have hr : Reach G a t := by
    by_contra h
    simp [hπ.miss h] at hm
  have hbase := hπ.hit hr
  obtain ⟨l,r,he,hl,hadj,hq⟩ := hbase.walk.cutArc hm
  rw [he] at hbase
  have hsmall := ((hbase.right hl (.cons hadj hq)).min _ hp).trans hlen
  refine Finset.mem_biUnion.mpr ⟨a,ha,List.mem_toFinset.mpr ?_⟩
  rw [he]
  rw [List.drop_append_of_le_length (by simp only [List.length_append]; omega)]
  exact List.mem_map.mpr ⟨(s,v), List.mem_append_right _ List.mem_cons_self,rfl⟩

end Near

section Count

variable [Fintype V] [DecidableEq V]

theorem charge_bound (A U : Finset V) (D : V → Finset V)
    (hd : ∀ ⦃x y⦄, x ≠ y → Disjoint (D x) (D y))
    (hc : ∀ x ∈ A, x ∈ U ∨ (D x ∩ U).Nonempty ∨ L ≤ (D x).card) :
    L * A.card ≤ U.card * L + U.card * L + Fintype.card V := by
  have h₁ : (∑ x ∈ A, if x ∈ U then L else 0) ≤ U.card * L := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2)
  have h₂ : (∑ x ∈ A, (D x ∩ U).card * L) ≤ U.card * L := by
    rw [← Finset.sum_mul,← Finset.card_biUnion]
    · apply Nat.mul_le_mul_right
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_inter.mp hx).2
    · exact fun _ _ _ _ hne => Disjoint.mono (Finset.inter_subset_left) (Finset.inter_subset_left) (hd hne)
  have h₃ : (∑ x ∈ A, (D x).card) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (s := A) (t := D) (fun _ _ _ _ hne => hd hne)]
    exact Finset.card_le_univ _
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Nat.mul_comm L,
    ← Finset.sum_const_nat (s := A) (m := L) (f := fun _ => L) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro x hx
  rcases hc x hx with hh | hh | hh
  · simp only [hh, ↓reduceIte]
    omega
  · have := Nat.le_mul_of_pos_left L (Finset.card_pos.mpr hh)
    omega
  · omega

def arrives (G : Graph V) (w : Arc V → W) (S : Finset V) (B : V → Prop)
    (t x : V) : Prop :=
  ∃ s ∈ S, ∃ F p, inside B F ∧ Opt (G.without F) w s t p ∧ Ends p x t

theorem charge (hπ : Tiebreaking G π) (hL : 0 < L)
    (hx : arrives G w S (baseline π S t) t x) :
    x ∈ near π S t L ∨
    (fiber (trimmed G (baseline π S t)) w t x ∩ near π S t L).Nonempty ∨
    L ≤ (fiber (trimmed G (baseline π S t)) w t x).card := by
  obtain ⟨s,hs,F,p,hF,hp,he⟩ := hx
  have hw := hp.shortest.walk.mono (G.without_sub F)
  by_cases hb : baseline π S t x
  · have hadj : G.adj x t := hw.mem_adj he.mem
    have hne : x ≠ t := fun h => G.loopless (h ▸ hadj)
    exact Or.inl (near_mem hπ hb hne (.single hadj) hL)
  have hsB : baseline π S t s := ⟨s,hs,(hπ.hit hw.reach).walk.start_mem⟩
  obtain ⟨a,q,ha,hq,hend⟩ := last_exit hF hsB hb hp he
  by_cases hqL : L ≤ q.length
  · exact Or.inr (Or.inr (hqL.trans (length_le_fiber hq hend)))
  have hne : a ≠ t := by
    rintro rfl
    have hm := hend.mem
    simp [hq.shortest.eq_nil] at hm
  refine Or.inr (Or.inl ⟨a,Finset.mem_inter.mpr ⟨mem_fiber.mpr ⟨q,hq,hend⟩,?_⟩⟩)
  exact near_mem hπ ha hne (hq.shortest.walk.mono (fun h => h.1)) (by omega)

/-- Fixed-target bound for any collection of final arcs with witnesses. -/
theorem target (hπ : Tiebreaking G π) (A : Finset V)
    (ha : ∀ x ∈ A, arrives G w S (baseline π S t) t x) :
    A.card ^ 2 ≤ 8 ^ 2 * Fintype.card V * S.card := by
  by_cases hS : S.Nonempty
  · change A.card ^ 2 ≤ (4*2) ^ 2 * Fintype.card V * S.card
    rw [← Nat.pow_one (Fintype.card V)]
    apply Counting.optimize (A := 2) (Finset.card_pos.mpr hS) (Finset.card_le_univ _) (by decide)
    intro L hL
    have hh := charge_bound A (near π S t L) (fiber (trimmed G (baseline π S t)) w t)
      (fun _ _ hne => disjoint_fibers hne) (fun x hx => charge hπ hL (ha x hx))
    have hsmall : (near π S t L).card * L ≤ S.card * L^2 := by
      rw [Nat.pow_two,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ near_card
    omega
  · have hz : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨s,hs,_⟩ := ha x hx
      exact hS ⟨s,hs⟩
    simp [hz]

/-- Bound for any arc family satisfying the fixed-target condition, with
empty sources and empty vertex types allowed. -/
theorem global (hπ : Tiebreaking G π) (A : Finset (Arc V))
    (ha : ∀ x t, (x,t) ∈ A → arrives G w S (baseline π S t) t x) :
    A.card ^ 2 ≤ 8 ^ 2 * Fintype.card V ^ 3 * S.card := by
  by_cases hA : A.Nonempty
  · obtain ⟨⟨s,u⟩,_⟩ := hA
    let P : V → Finset V := fun t => Finset.univ.filter fun x => (x,t) ∈ A
    obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image
      (fun t => (P t).card) ⟨u,Finset.mem_univ u⟩
    have htarget := target (w := w) (t := t) (S := S) hπ (P t)
      (fun x h => ha x t (Finset.mem_filter.mp h).2)
    have hcount : A.card ≤ Fintype.card V * (P t).card := by
      have hsub : A ⊆ Finset.univ.biUnion (fun t => (P t).image fun x => (x,t)) := by
        rintro ⟨x,y⟩ hxy
        exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,Finset.mem_image.mpr
          ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩,rfl⟩⟩
      apply (Finset.card_le_card hsub).trans
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _y : V, (P t).card := Finset.sum_le_sum
          (fun y hy => Finset.card_image_le.trans (ht y hy))
        _ = _ := by simp
    apply (Nat.pow_le_pow_left hcount _).trans
    rw [Nat.mul_pow]
    apply (Nat.mul_le_mul_left _ htarget).trans
    rw [show Fintype.card V ^ 3 = Fintype.card V ^ 2 * Fintype.card V from Nat.pow_succ _ _]
    exact le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

variable {ρ : Family V} {f : Nat}

def internalPred (G : Graph V) (ρ : Family V) (f : Nat) (S : Finset V) (t x : V) : Prop :=
  ∃ s ∈ S, ∃ F, Valid G F ∧ F.length ≤ f ∧ inside (baseline (ρ []) S t) F ∧
    Reach (G.without F) s t ∧ Ends (ρ F s t) x t

noncomputable def internalArcs (G : Graph V) (ρ : Family V) (f : Nat) (S : Finset V) :
    Finset (Arc V) := by
  classical
  exact Finset.univ.filter (fun a => internalPred G ρ f S a.2 a.1)

omit [DecidableEq V] in
theorem mem_internalArcs :
    (x,t) ∈ internalArcs G ρ f S ↔ internalPred G ρ f S t x := by
  classical
  simp [internalArcs]

theorem internal_subset_overlay :
    internalArcs G ρ f S ⊆ overlay G ρ f S := by
  rintro ⟨x,t⟩ hm
  obtain ⟨s,hs,F,hv,hf,_,hr,he⟩ := mem_internalArcs.mp hm
  exact mem_overlay.mpr ⟨s,hs,F,hv,hf,hr,he⟩

/-- For the actual selected paths, arbitrary fault budget. -/
theorem internal_bound (hg : Generates G f w ρ) (S : Finset V) :
    (internalArcs G ρ f S).card ^ 2 ≤ 8 ^ 2 * Fintype.card V ^ 3 * S.card := by
  have hπ : Tiebreaking G (ρ []) := (hg [] (by simp [Valid]) (Nat.zero_le _)).scheme
  apply global (w := w) hπ
  intro x t hm
  obtain ⟨s,hs,F,hv,hf,hi,hr,he⟩ := mem_internalArcs.mp hm
  exact ⟨s,hs,F,_,hi,(hg F hv hf).hit hr,he⟩

end Count
end RestorableShortestPaths.InternalFaults

