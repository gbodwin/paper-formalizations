prelude
import Pack
import Init.Data.List.FinRange
namespace Balls
open JointCover Host Fabric
variable {V E : Type} {phys : E → V × V} {G : List E}
    {U R vs : List V} {b r i j t : Nat} {x y : V}

def Short (phys : E → V × V) (G : List E) (r : Nat) (c : List V) : Prop :=
  c.Nodup ∧ 0 < c.length ∧ ∀ x ∈ c, ∀ y ∈ c, AtMost phys G r (x,y)

def Covers (phys : E → V × V) (G : List E) (cs : List (List V)) (x : V) : Prop :=
  ∃ c ∈ cs, ∀ y, AtMost phys G 1 (x,y) → y ∈ c

noncomputable section
def pick (l : List V) (p : V → Prop) : List V := by
  classical exact l.filter fun v => decide (p v)

theorem pick_iff {p : V → Prop} : x ∈ pick U p ↔ x ∈ U ∧ p x := by
  classical simp [pick]

theorem pick_le (p : V → Prop) : (pick U p).length ≤ U.length := List.length_filter_le _ _

theorem partition (U : List V) (p : V → Prop) :
    (pick U p).length + (pick U (fun x => ¬p x)).length = U.length := by
  classical
  have h := (List.filter_append_perm (fun v => decide (p v)) U).length_eq
  simpa [pick] using h

theorem growth (a : Nat → Nat) (hr : 0 < r) (h0 : 0 < a 0)
    (hmax : a r ≤ b^r) :
    ∃ i, i < r ∧ a (i+1) ≤ a i * b := by
  apply Classical.byContradiction
  intro hn
  have step (j : Nat) (hj : j < r) : a j * b < a (j+1) :=
    Nat.lt_of_not_ge (fun e => hn ⟨j,hj,e⟩)
  have lower : ∀ j, j ≤ r → b^j ≤ a j := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
        (Nat.le_of_lt (step j hj))
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ] at hmax
    exact Nat.not_le_of_lt (step r (by omega))
      (Nat.le_trans hmax (Nat.mul_le_mul_right _ (lower r (by omega))))

/-- One ball-growing step. The cluster covers the inner centers, and its
terminals cannot occur within one hop of a remaining outside center. -/
theorem grow (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (hp : 0 < U.length) (hs : U.length ≤ b^r) :
    ∃ c shell tail : List V, Short phys G (4*r) c ∧ tail.length < U.length ∧
      (shell.length + tail.length)*b ≤ U.length*(b-1) + tail.length ∧
      (∀ x ∈ U, x ∈ shell ∨ x ∈ tail ∨ Covers phys G [c] x) ∧
      (∀ y ∈ c, ∃ x ∈ U, AtMost phys G 1 (x,y)) ∧
      tail ⊆ U ∧ (∀ y ∈ c, ∀ z ∈ tail, ¬AtMost phys G 1 (z,y)) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hp
  let P := fun (i : Nat) (v : V) => AtMost phys G (2*i) (x,v)
  let a := fun i => (pick U (P i)).length
  have hx' (i : Nat) : x ∈ pick U (P i) := pick_iff.mpr ⟨hx,stay _ _ _ _⟩
  obtain ⟨i,hi,hg⟩ := growth a hr (List.length_pos_of_mem (hx' 0))
    (Nat.le_trans (pick_le _) hs)
  let outer := pick U (P (i+1))
  let tail := pick U (fun v => ¬P (i+1) v)
  let shell := pick outer (fun v => ¬P i v)
  let c := pick vs (fun y => ∃ z ∈ U, P i z ∧ AtMost phys G 1 (z,y))
  have hcard : outer.length + tail.length = U.length := partition U _
  have hpos : 0 < outer.length := List.length_pos_of_mem (hx' (i+1))
  have hne : x ∈ c := pick_iff.mpr ⟨hv _,x,hx,stay _ _ _ _,stay _ _ _ _⟩
  have reach : ∀ y ∈ c, AtMost phys G (2*i+1) (x,y) := by
    intro y hy
    obtain ⟨_,z,_,hz,hzy⟩ := pick_iff.mp hy
    exact chain hz hzy (Nat.le_refl _)
  refine ⟨c,shell,tail,⟨hu.filter _,List.length_pos_of_mem hne,?_⟩,by omega,?_,?_,?_,?_,?_⟩
  · intro y hy z hz
    exact chain (rev (reach _ hy)) (reach _ hz) (by omega)
  · have hpart : (pick outer (P i)).length + shell.length = outer.length := partition outer _
    have he : pick outer (P i) = pick U (P i) := by
      classical
      unfold outer pick
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases h : P i v
      · have h' : P (i+1) v := enlarge (fun _ ha => ha) (by omega) h
        simp [h,h']
      · simp [h]
    rw [he] at hpart
    change a i + shell.length = outer.length at hpart
    change outer.length ≤ a i*b at hg
    have eq : U.length = a i + (shell.length + tail.length) := by omega
    have hh := congrArg (fun z => z*b) eq
    simp only [Nat.add_mul] at hh
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul]
    omega
  · intro v h
    by_cases ha : P i v
    · exact .inr (.inr ⟨c,by simp,fun y hy => pick_iff.mpr ⟨hv _,v,h,ha,hy⟩⟩)
    by_cases ho : P (i+1) v
    · exact .inl (pick_iff.mpr ⟨pick_iff.mpr ⟨h,ho⟩,ha⟩)
    · exact .inr (.inl (pick_iff.mpr ⟨h,ho⟩))
  · intro y hy
    obtain ⟨_,z,hz,_,hd⟩ := pick_iff.mp hy
    exact ⟨z,hz,hd⟩
  · exact fun _ h => (pick_iff.mp h).1
  · intro y hy z hz hd
    apply (pick_iff.mp hz).2
    exact chain (reach y hy) (rev hd) (by omega)

end


variable [DecidableEq V]

def overlap (v : V) (cs : List (List V)) :=
  mass cs (fun c => if v ∈ c then 1 else 0)

theorem disjoint_round (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (hb : 0 < b) (U : List V) (hs : U.length ≤ b^r) :
    ∃ cs : List (List V), ∃ R : List V,
      (∀ c ∈ cs, Short phys G (4*r) c) ∧ R.length*b ≤ U.length*(b-1) ∧
      (∀ x ∈ U, x ∈ R ∨ Covers phys G cs x) ∧
      (∀ c ∈ cs, ∀ y ∈ c, ∃ x ∈ U, AtMost phys G 1 (x,y)) ∧
      ∀ v, overlap v cs ≤ 1 := by
  induction U using WellFounded.induction (measure (fun l : List V => l.length)).wf with
  | h U ih =>
    by_cases hp : 0 < U.length
    · obtain ⟨c,shell,tail,good,hl,cost,hcov,near,sub,far⟩ := grow phys G hv hu hr hp hs
      obtain ⟨cs,R,good',cost',hcov',near',bound⟩ :=
        ih tail hl (Nat.le_trans (Nat.le_of_lt hl) hs)
      refine ⟨c::cs,shell++R,?_,?_,?_,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨good,good'⟩
      · rw [List.length_append,Nat.add_mul]
        rw [Nat.add_mul] at cost
        rw [Nat.mul_sub_left_distrib,Nat.mul_one] at cost'
        have := Nat.le_mul_of_pos_right tail.length hb
        omega
      · intro x hx
        rcases hcov x hx with h|h|h
        · exact .inl (List.mem_append.mpr (.inl h))
        · rcases hcov' x h with h' | ⟨p,hp',hh⟩
          · exact .inl (List.mem_append.mpr (.inr h'))
          · exact .inr ⟨p,List.mem_cons.mpr (.inr hp'),hh⟩
        · obtain ⟨p,hp',hh⟩ := h
          exact .inr ⟨p,by simp [List.mem_singleton.mp hp'],hh⟩
      · refine List.forall_mem_cons.mpr ⟨near,?_⟩
        intro c' hc y hy
        obtain ⟨v,hv',hd⟩ := near' c' hc y hy
        exact ⟨v,sub hv',hd⟩
      · intro v
        unfold overlap
        rw [mcons]
        by_cases h : v ∈ c
        · have none : ∀ c' ∈ cs, v ∉ c' := by
            intro c' hc hv'
            obtain ⟨x,hx,hd⟩ := near' _ hc v hv'
            exact far v h x hx hd
          have he : overlap v cs = 0 := by
            unfold overlap
            rw [list_congr (g := fun _ => 0) (fun c hc => by simp [none c hc]),mconst,Nat.mul_zero]
          simp only [ite_eq_left h]
          exact Nat.le_of_eq (congrArg (fun n => 1+n) he)
        · simpa [h,overlap] using bound v
    · have hn := List.length_eq_zero_iff.mp (show U.length = 0 by omega)
      subst U
      exact ⟨[],[],by simp [overlap]⟩

theorem rounds (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hr : 0 < r) (hb : 0 < b) (U : List V) (hs : U.length ≤ b^r) (t : Nat) :
    ∃ cs : List (List V), ∃ R : List V,
      (∀ c ∈ cs, Short phys G (4*r) c) ∧ R.length*b^t ≤ U.length*(b-1)^t ∧
      (∀ x ∈ U, x ∈ R ∨ Covers phys G cs x) ∧ ∀ v, overlap v cs ≤ t := by
  induction t with
  | zero => exact ⟨[],U,by simp,by simp,fun _ hx => .inl hx,by simp [overlap]⟩
  | succ t ih =>
    obtain ⟨cs,R,hc,hcost,hcover,hv'⟩ := ih
    have hs' : R.length ≤ b^r := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^t)
      exact Nat.le_trans hcost (Nat.mul_le_mul hs (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    obtain ⟨ds,Q,hd,hc',hcov',_,hw'⟩ := disjoint_round phys G hv hu hr hb R hs'
    refine ⟨ds++cs,Q,?_,?_,?_,?_⟩
    · intro c h
      exact (List.mem_append.mp h).elim (hd c) (hc c)
    · rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm Q.length]
      apply Nat.le_trans (Nat.mul_le_mul_right (b^t) hc')
      rw [Nat.mul_right_comm R.length]
      exact Nat.mul_le_mul_right _ hcost
    · intro x hx
      rcases hcover x hx with h | ⟨c,hc',h'⟩
      · rcases hcov' x h with h'|⟨c,hc',h'⟩
        · exact .inl h'
        · exact .inr ⟨c,List.mem_append.mpr (.inl hc'),h'⟩
      · exact .inr ⟨c,List.mem_append.mpr (.inr hc'),h'⟩
    · intro v
      unfold overlap
      rw [appMass,Nat.add_comm]
      exact Nat.add_le_add (hv' v) (hw' v)


theorem growth_factor (a t : Nat) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc a ((a+1)^t)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [← Nat.mul_assoc,Nat.mul_right_comm (a+(t+1)),Nat.mul_right_comm (a+t)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]
    omega

theorem binary_growth {b : Nat} (hb : 4 ≤ b) : b*b ≤ 2^b := by
  suffices h : ∀ t : Nat, (t+4)*(t+4) ≤ 2^(t+4) by
    simpa [Nat.sub_add_cancel hb] using h (b-4)
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+4=t+4+1 by omega,Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    have h : 4*(t+4) ≤ (t+4)*(t+4) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem halve {b : Nat} (hb : 4 ≤ b) : (b-1)^b*2 < b^b := by
  let a := b-1
  have he : a+1=b := by unfold a; omega
  have ha : 0 < a := by omega
  have h := growth_factor a b
  rw [he] at h
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  change a*(a^b*2) < _
  apply Nat.lt_of_lt_of_le _ h
  rw [← Nat.mul_assoc,Nat.mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos ha)

theorem enough {n b t : Nat} (hb : 4 ≤ b) (ht : 0 < t)
    (hn : n ≤ b^(2*t)) :
    n*(b-1)^(t*(b*b)) < b^(t*(b*b)) := by
  have h := Nat.pow_lt_pow_left (halve hb) (show b ≠ 0 by omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  have h' := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left ((b-1)^(b*b)) (binary_growth hb)) h
  have h'' := Nat.pow_lt_pow_left h' (show t ≠ 0 by omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (b*b) t] at h''
  rw [Nat.mul_comm n]
  rw [Nat.pow_mul,Nat.pow_two] at hn
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hn) h''

theorem distinct_indices (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have h := congrArg Fin.val he
  rw [List.getElem_finRange hi,List.getElem_finRange hj] at h
  exact Nat.ne_of_lt hij h

omit [DecidableEq V] in
theorem indexed (cs : List (List V)) : ((List.finRange cs.length).map cs.get) = cs := by
  apply List.ext_getElem (by simp)
  intro i h _
  rw [List.getElem_map,List.getElem_finRange]
  rfl

/-- Radius-one neighborhood cover measured by distances in the host.
The returned clusters have weak diameter at most 8t. -/
theorem neighborhood (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (hu : vs.Nodup)
    (hb : 4 ≤ b) (ht : 0 < t) (hn : vs.length ≤ b^(2*t)) :
    ∃ cs : List (List V), (∀ x, Covers phys G cs x) ∧
      Bounds.Neighborhood phys G (List.finRange cs.length) cs.get (t*(b*b)) (8*t) := by
  obtain ⟨cs,R,hc,hcost,hcov,hb'⟩ :=
    rounds phys G hv hu (by omega : 0 < 2*t) (by omega : 0 < b) vs hn (t*(b*b))
  have hempty : R = [] := by
    have h := Nat.lt_of_le_of_lt hcost (enough hb ht hn)
    apply List.length_eq_zero_iff.mp
    by_cases hpos : 0 < R.length
    · exact False.elim (Nat.not_le_of_lt h (Nat.le_mul_of_pos_left _ hpos))
    · omega
  have covers : ∀ x, Covers phys G cs x := by
    intro x
    rcases hcov x (hv x) with h | h
    · simp [hempty] at h
    · exact h
  refine ⟨cs,covers,distinct_indices _,fun j => (hc _ (cs.get_mem j)).1,
    fun j => (hc _ (cs.get_mem j)).2.1,?_,?_,?_⟩
  · intro e he
    obtain ⟨c,hm,hx⟩ := covers (phys e).1
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨i,List.mem_finRange _,hx _ (stay _ _ _ _),hx _
      ⟨[e],.step _,Nat.le_refl _,by simpa⟩⟩
  · intro v
    have h := hb' v
    unfold overlap at h
    rw [← indexed cs,mapMass] at h
    exact h
  · intro j _ x hx y hy
    rw [show 8*t = 4*(2*t) by omega]
    exact (hc _ (cs.get_mem j)).2.2 _ hx _ hy
end Balls

