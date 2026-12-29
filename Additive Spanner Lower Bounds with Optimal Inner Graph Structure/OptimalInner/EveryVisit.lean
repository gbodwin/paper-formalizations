import OptimalInner.Density

/-! Full lifted paths, with absolute unit-step times. Every internal visit
has its own set of f private graph edges, including visits beyond the
balanced segment used in the budget argument. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe
noncomputable section

variable {m ν f d ψ : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} (g : Good m ν f d ψ a r c h)

def leg (g : Good m ν f d ψ a r c h) (p : Label) (i : ℕ) : ℕ → Attach.Site m ν :=
  Classical.choose (Attach.realization g.inner (visit A p i).1
    (visit A p i).2.1 (visit A p i).2.2)

theorem leg_spec (p : Label) (i : ℕ) :
    Runs (Attach.Edge f d) (leg A g p i) (Attach.length m ν f d) ∧
    leg A g p i 0 = Attach.Site.branch (Attach.src (visit A p i).1 (visit A p i).2.1) (Tree.root d) ∧
    leg A g p i (Attach.length m ν f d) =
      Attach.Site.branch (Attach.dst (visit A p i).1 (visit A p i).2.2) (Tree.root d) := by
  have w := Classical.choose_spec (Attach.realization g.inner (visit A p i).1
    (visit A p i).2.1 (visit A p i).2.2)
  exact ⟨w.2.2,w.1,w.2.1⟩

theorem leg_on (hp : p ∈ family a r (labels c h)) (i : ℕ) :
    OnVisit A f d p i (leg A g p i) := by
  obtain ⟨w,s,t⟩ := leg_spec A g p i
  obtain ⟨u,v⟩ := aligned A hp d i
  exact ⟨w,s.trans u.symm,t.trans v.symm⟩

theorem leg_injective (p : Label) (i : ℕ) {s t : ℕ} (hs : s ≤ Attach.length m ν f d)
    (ht : t ≤ Attach.length m ν f d) (e : leg A g p i s = leg A g p i t) : s = t := by
  obtain ⟨w,start,stop⟩ := leg_spec A g p i
  let L := Attach.length m ν f d
  have mono (x y : ℕ) (hy : y ≤ L) (eq : leg A g p i x = leg A g p i y) : y ≤ x := by
    by_contra! lt
    have pre := Travel.slice w 0 x (by change 0+x ≤ L; omega)
    have post := Travel.slice w y (L-y) (by change _ ≤ L; omega)
    rw [Nat.zero_add,eq] at pre
    rw [Nat.add_sub_of_le hy] at post
    obtain ⟨π,s₀,t₀,path⟩ := Travel.join pre post
    have len := (Attach.claim_A_9 g.inner path (s₀.trans start) (t₀.trans stop)
      (by change _ ≤ L; omega)).1
    unfold L at *
    omega
  exact le_antisymm (mono t s hs e.symm) (mono s t ht e)

def span (m ν f d ψ : ℕ) := Attach.length m ν f d + ψ

def pointAt (g : Good m ν f d ψ a r c h) (p : Label) (i t : ℕ) : Point (Base m ν) :=
  if t ≤ Attach.length m ν f d then place (atV p i) (leg A g p i t)
  else .inr (arc p i,t-Attach.length m ν f d)

def liftAt (g : Good m ν f d ψ a r c h) (p : Label) (t : ℕ) :=
  pointAt A g p (t / span m ν f d ψ) (t % span m ν f d ψ)

theorem lift_index (p : Label) (i t : ℕ) (ht : t < span m ν f d ψ) :
    liftAt A g p (span m ν f d ψ*i+t) = pointAt A g p i t := by
  have pos : 0 < span m ν f d ψ := by unfold span; have := g.pipe; omega
  rw [liftAt,Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ht,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

theorem lift_leg (p : Label) (i : ℕ) {t : ℕ} (ht : t ≤ Attach.length m ν f d) :
    liftAt A g p (span m ν f d ψ*i+t) = place (atV p i) (leg A g p i t) := by
  rw [lift_index A g p i t (by unfold span; have := g.pipe; omega),pointAt,ite_eq_left ht]

theorem lift_pipe (hp : p ∈ family a r (labels c h)) (i : ℕ) {t : ℕ} (ht : t ≤ ψ) :
    liftAt A g p (span m ν f d ψ*i+Attach.length m ν f d+t) =
      (pipes A a r d g.pipe).atIndex (arc p i) t := by
  let L := Attach.length m ν f d
  by_cases last : t = ψ
  · subst t
    rw [Nat.add_assoc,show L+ψ = span m ν f d ψ from rfl,← Nat.mul_succ]
    have e := lift_leg A g p (i+1) (Nat.zero_le L)
    rw [Nat.add_zero] at e
    rw [e,(leg_on A g hp (i+1)).2.1]
    have en := enter_eq A d p i
    change Sum.inl (enter A d p (i+1)) =
      (pipes A a r d g.pipe).atIndex (arc p i) (pipes A a r d g.pipe).ψ
    rw [Bundle.last,en]; rfl
  by_cases zero : t = 0
  · subst t
    rw [Nat.add_zero,lift_leg A g p i le_rfl,(leg_on A g hp i).2.2,Bundle.first]
    rfl
  rw [Nat.add_assoc,lift_index A g p i _ (by unfold span; omega),pointAt,
    ite_eq_right (by omega),Nat.add_sub_cancel_left,Bundle.atIndex,ite_eq_right zero,ite_eq_right (show ¬t = (pipes A a r d g.pipe).ψ from last)]

theorem lift_injective (hp : p ∈ family a r (labels c h)) :
    Function.Injective (liftAt A g p) := by
  have inj := (realize g.rp g.large g.dirs).simple p hp
  have uniq {i j s t : ℕ} (e : pointAt A g p i s = pointAt A g p j t) :
      i = j ∧ s = t := by
    unfold pointAt place at e
    split_ifs at e with hs ht ht
    · obtain ⟨a₁,b⟩ := Prod.mk.inj (Sum.inl.inj e)
      have eq := inj a₁
      subst j
      exact ⟨rfl,leg_injective A g p i hs ht b⟩
    · obtain ⟨a₁,b⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact ⟨inj (congrArg Prod.fst a₁),by omega⟩
  intro x y eq
  unfold liftAt at eq
  obtain ⟨a₁,b⟩ := uniq eq
  have z := Nat.div_add_mod x (span m ν f d ψ)
  rw [a₁,b,Nat.div_add_mod] at z
  exact z.symm

include g in
theorem lift_bounds (hp : p ∈ family a r (labels c h)) : 1 < steps a r p := by
  have h := (family_iff.mp hp).2
  have u := g.large
  have v := g.rp
  by_contra! e
  have k : (steps a r p : ℤ) ≤ 1 := by exact_mod_cast e
  nlinarith

theorem lift_run (hp : p ∈ family a r (labels c h)) {t : ℕ}
    (lo : Attach.length m ν f d ≤ t) (hi : t < span m ν f d ψ * steps a r p) :
    (graph A g).adj (liftAt A g p t) (liftAt A g p (t+1)) := by
  let W := span m ν f d ψ
  let L := Attach.length m ν f d
  have pos : 0 < W := by unfold W span; have := g.pipe; omega
  let i := t/W
  let j := t%W
  have ii : i < steps a r p := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  have jj : j < W := Nat.mod_lt _ pos
  have time : W*i+j = t := Nat.div_add_mod t W
  by_cases inner : j < L
  · have ip : 0 < i := by
      by_contra! bad
      rw [show i = 0 from Nat.eq_zero_of_le_zero bad,Nat.mul_zero,Nat.zero_add] at time
      exact (show L ≤ t from lo).not_gt (time ▸ inner)
    rw [← time,Nat.add_assoc,lift_leg A g p i inner.le,lift_leg A g p i inner]
    exact Or.inr ⟨_,_,rfl,rfl,p,hp,i,ip,ii,_,leg_on A g hp i,j,inner,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · have len : W = L+ψ := rfl
    have jp : j-L < ψ := by omega
    have eq : t = W*i+L+(j-L) := by omega
    rw [eq,Nat.add_assoc (W*i+L),lift_pipe A g hp i jp.le,lift_pipe A g hp i jp]
    exact Or.inl ⟨arc p i,arc_iff.mpr ⟨p,hp,i,ii,rfl⟩,j-L,jp,Or.inl ⟨rfl,rfl⟩⟩

def edgeTime (g : Good m ν f d ψ a r c h) (p : Label) (t : ℕ) :
    Finset (Point (Base m ν)) := {liftAt A g p t,liftAt A g p (t+1)}

def fullEdges (g : Good m ν f d ψ a r c h) (p : Label) : Saved m ν :=
  (Finset.Ico (Attach.length m ν f d) (span m ν f d ψ * steps a r p)).image (edgeTime A g p)

theorem full_sub (hp : p ∈ family a r (labels c h)) :
    fullEdges A g p ⊆ (graph A g).edges := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ht
  exact ((graph A g).pair).mpr (lift_run A g hp lo hi)

def witnessEdge (p : Label) (i : ℕ) (j : Fin f) :=
  (Attach.corePair (visit A p i,j)).image (place (atV p i))

theorem witness_time (p : Label) (i : ℕ) (j : Fin f) :
    edgeTime A g p (span m ν f d ψ*i+(Attach.D m ν d+j.val)) = witnessEdge A p i j := by
  have hi : Attach.D m ν d+j.val < Attach.length m ν f d := by
    unfold Attach.length; omega
  obtain ⟨w,s,t⟩ := leg_spec A g p i
  rw [edgeTime,Nat.add_assoc _ (Attach.D m ν d+j.val) 1,lift_leg A g p i hi.le,
    lift_leg A g p i hi,witnessEdge,← Attach.core_at g.inner w s t le_rfl j,
    Finset.image_insert,Finset.image_singleton]

theorem witness_used (p : Label) {i : ℕ} (ip : 0 < i) (hi : i < steps a r p) (j : Fin f) :
    witnessEdge A p i j ∈ fullEdges A g p := by
  rw [← witness_time A g p i j]
  refine Finset.mem_image.mpr ⟨_,Finset.mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
  · have le := Nat.le_mul_of_pos_right (span m ν f d ψ) ip
    have z : span m ν f d ψ = Attach.length m ν f d+ψ := rfl
    omega
  · have le := Nat.mul_le_mul_left (span m ν f d ψ) hi
    rw [Nat.mul_succ] at le
    have z : span m ν f d ψ = Attach.D m ν d+f+Attach.D m ν d+ψ := rfl
    omega

theorem hit_in_leg (q : Label) (t : ℕ) (v : Vertex) (z : Core.Pt)
    (e : liftAt A g q t = place v (.grid z)) :
    ∃ i j, t = span m ν f d ψ*i+j ∧ j < Attach.length m ν f d := by
  let W := span m ν f d ψ
  let i := t/W
  let j := t%W
  refine ⟨i,j,(Nat.div_add_mod t W).symm,?_⟩
  change pointAt A g q i j = _ at e
  unfold pointAt place at e
  split at e
  · rename_i le
    exact lt_of_le_of_ne le (by
      intro eq
      rw [eq,(leg_spec A g q i).2.2] at e
      simp at e)
  · contradiction

theorem witness_exclusive (hp : p ∈ family a r (labels c h)) {q : Label}
    (hq : q ∈ family a r (labels c h)) (i : ℕ) (j : Fin f)
    (hit : witnessEdge A p i j ∈ fullEdges A g q) : p = q := by
  obtain ⟨t,-,eq⟩ := Finset.mem_image.mp hit
  have mem : liftAt A g q t ∈ witnessEdge A p i j := by rw [← eq]; exact Finset.mem_insert_self ..
  obtain ⟨site,hs,hs'⟩ := Finset.mem_image.mp mem
  obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b,l,rfl,lt⟩ := hit_in_leg A g q t _ z hs'.symm
  rw [edgeTime,Nat.add_assoc _ l 1,lift_leg A g q b lt.le,lift_leg A g q b lt] at eq
  let pair : Finset (Attach.Site m ν) := {leg A g q b l,leg A g q b (l+1)}
  have img : pair.image (place (atV q b)) = witnessEdge A p i j := by
    simpa only [pair,Finset.image_insert,Finset.image_singleton] using eq
  obtain ⟨same,edge⟩ := placed_inj (show pair.Nonempty by simp [pair]) img
  obtain ⟨w,s,u⟩ := leg_spec A g q b
  have visitEq := (Attach.claim_A_10 g.inner w s u le_rfl (visit A p i,j) lt edge).1
  exact (visit_inj A g.cp g.hp g.rad g.large hp hq same.symm visitEq).1

theorem theorem_6_9_2 {i : ℕ} (hp : p ∈ family a r (labels c h))
    (ip : 0 < i) (il : i < steps a r p) :
    ∃ S : Saved m ν, S.card = f ∧ S ⊆ (graph A g).edges ∧ S ⊆ fullEdges A g p ∧
      (∀ j : Fin f, edgeTime A g p (span m ν f d ψ * i + (Attach.D m ν d+j.val)) ∈ S) ∧
      ∀ q ∈ family a r (labels c h), p ≠ q → Disjoint S (fullEdges A g q) := by
  let S := (Finset.univ : Finset (Fin f)).image (witnessEdge A p i)
  have inj : Function.Injective (witnessEdge (f := f) A p i) := by
    intro j l eq
    have ne : (Attach.corePair (visit A p i,j)).Nonempty := by
      simp [Attach.corePair,Attach.asGrid,Core.edge]
    exact (Prod.mk.inj (Attach.core_inj (placed_inj ne eq).2)).2
  have sub : S ⊆ fullEdges A g p := by
    intro e he
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
    exact witness_used A g p ip il j
  refine ⟨S,?_,sub.trans (full_sub A g hp),sub,?_,?_⟩
  · unfold S
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · intro j
    rw [witness_time]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro q hq diff
    apply Finset.disjoint_left.mpr
    intro e he hq'
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
    exact diff (witness_exclusive A g hp hq i j hq')

open scoped Classical in
theorem full_count :
    ((family a r (labels c h)).image (fullEdges A g)).card =
      (family a r (labels c h)).card := by
  apply Finset.card_image_iff.mpr
  intro p hp q hq eq
  have fp : 0 < f := by
    have pos := Nat.mul_pos (Attach.nu_pos g.inner) (Attach.nu_pos g.inner)
    rw [g.inner.size] at pos
    exact Nat.pos_of_mul_pos_left pos
  let j : Fin f := ⟨0,fp⟩
  apply witness_exclusive A g hp hq 1 j
  rw [← eq]
  exact witness_used A g p (by decide) (lift_bounds g hp) j

end
end OptimalInner.Obstacle
