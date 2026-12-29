prelude
import SparseHost
namespace Transfer
open JointCover Fabric Host Paper SparseHost
variable {V E : Type} [DecidableEq E] [DecidableEq V]
    {phys : E → V × V} {input K H G F : List E} {vs : List V}
    {L C W m u f d ell : Nat}

/-- Finite weighted rigidity interface in the one-hop flow formulation.
All integral one-hop requests up to W must be routable, not only the faults. -/
def WeightedRepair (phys : E → V × V) (f W L C ell : Nat) : Prop :=
  ∀ H : List E, OffDiagonal phys H 1 W L C →
    ∀ F : List E, F.Nodup → F ⊆ H → (∀ v, load phys F v ≤ f) →
      ∀ e ∈ F, AtMost phys (avoid H F) ell (phys e)

theorem along_split (hs : Split input K G)
    (hp : FaultSpanner phys (K++G) H f ell) : FaultSpanner phys input H f ell := by
  refine ⟨fun e he => (hs e).mpr (hp.1 e he),?_⟩
  intro F hn hl x y t h
  apply hp.2 F hn hl x y t
  apply enlarge _ (Nat.le_refl _) h
  intro e he
  obtain ⟨hi,hf⟩ := avoid_iff.mp he
  exact avoid_iff.mpr ⟨(hs e).mp hi,hf⟩

theorem lift_repair (sub : H ⊆ G) (hc : Carries phys G H W L C) (hw : 0 < W)
    (hpos : 1 ≤ ell) (repair : WeightedRepair phys f W L C ell) :
    FaultSpanner phys G H f (L*ell) := by
  refine ⟨fun _ h => sub h,?_⟩
  intro faults hn hl x y t hp
  let bad := faults.filter fun e => decide (e ∈ H)
  have hsub : bad ⊆ H := fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
  have load_ok : ∀ v, load phys bad v ≤ f := fun v =>
    Nat.le_trans (filter_mass faults _ _) (hl v)
  have fix := repair H (self_router sub hc) bad (hn.filter _) hsub load_ok
  have heq : avoid H bad = avoid H faults := by
    unfold avoid
    apply List.filter_congr
    intro e he
    simp [bad,he]
  rw [heq] at fix
  obtain ⟨w,hw'⟩ := hp
  apply substitute_bound hw'
  intro e he
  obtain ⟨p,hp⟩ := pre_stretch hc hw e (avoid_iff.mp (hw'.2.2 e he)).1
  apply substitute_bound hp
  intro a ha
  have hH := hp.2.2 a ha
  by_cases h : a ∈ faults
  · exact fix a (List.mem_filter.mpr ⟨h,decide_eq_true hH⟩)
  · exact single_edge (avoid_iff.mpr ⟨hH,h⟩) hpos

/-- No host, router or geometric assumptions. A hypothetical improvement for
all weighted one-hop routing hosts yields a sparse fault spanner. -/
theorem conditional (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u))
    (hf : 0 < f) (hpos : 1 ≤ ell)
    (repair : WeightedRepair phys f (outW vs.length f m u) (outL u)
      (outC vs.length f m u) ell) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f (outL u*ell) := by
  obtain ⟨K,G,H,hsp,hsub,hl,hc⟩ := sparse_decomposition phys input f hv hn hm hu hs
  obtain ⟨hc',hl'⟩ := positive (n := vs.length) (m := m) (f := f) hu
  have hw : 0 < outW vs.length f m u := Nat.mul_pos hf (Nat.mul_pos (by omega) hc')
  exact ⟨K++H,hl,along_split hsp (append_kept K (lift_repair hsub hc hw hpos repair)
    (Nat.mul_pos hl' hpos))⟩

def names (F : List E) (d : Nat) := F.flatMap fun e => (List.range d).map (Prod.mk e)

omit [DecidableEq V] [DecidableEq E] in
theorem name_mass (F : List E) (d : Nat) (w : E → Nat) :
    mass (names F d) (fun a => w a.1) = mass F w * d := by
  unfold names
  rw [mjoin,← mscale]
  apply list_congr
  intro a _
  rw [mapMass]
  simpa only [List.length_range,Nat.mul_comm] using mconst (List.range d) (w a)

theorem replicated (host : OffDiagonal phys H 1 (f*d) L C)
    (hn : F.Nodup) (hs : F ⊆ H) (hd : ∀ e ∈ F, (phys e).1 ≠ (phys e).2)
    (hl : ∀ v, load phys F v ≤ f) :
    ∃ p, Routes phys phys F H d L C p := by
  let g := fun a : E × Nat => phys a.1
  have uniq : (names F d).Nodup := by
    apply Grid.uniqJoin hn Prod.fst
    · intro x
      exact Grid.uniqMap List.nodup_range (by intro i j h; simpa using h)
    · intro x a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
  have supp : ∀ a ∈ names F d, a.1 ∈ F := by
    intro a ha
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact he
  have load_ok : ∀ v, load g (names F d) v ≤ f*d := by
    intro v
    change mass (names F d) (fun a => incident phys v a.1) ≤ _
    rw [name_mass]
    exact Nat.mul_le_mul_right d (hl v)
  obtain ⟨r,hr⟩ := host _ g (names F d) uniq (fun a ha => hd _ (supp a ha))
    (fun a ha => single_edge (hs (supp a ha)) (Nat.le_refl _)) load_ok
  refine ⟨(names F d).map (fun a => (a.1,r a)),?_,?_,?_⟩
  · intro job hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact hr.1 a ha
  · intro e he
    rw [mapMass]
    change d ≤ mass (names F d) (fun a => hit e a.1)
    rw [name_mass]
    exact Nat.le_mul_of_pos_left _ (by change 1 ≤ mass F (hit e); simpa [hit] using summand he (hit e))
  · intro e
    unfold used
    rw [List.flatMap_map]
    exact hr.2 e

theorem finite_repair (hv : ∀ v, v ∈ vs)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hs : vs.length ≤ m^(20*u)) (hC : 0 < C) (hL : 0 < L) :
    WeightedRepair phys f (f*(m*C)) L C (L^(40*u+1)) := by
  intro H host F hn hf hl
  exact finite_rigidity (simple_size hv inj) hL (stopping hm hC hs) H F hn
    (fun _ h => hf h) (replicated host hn hf (fun e _ => loopless e) hl)

/-- Explicit unconditional finite bound for simple undirected graphs. -/
theorem finite_spanner (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u)) (hf : 0 < f) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f ((outL u)^(40*u+2)) := by
  obtain ⟨hc,hl⟩ := positive (n := vs.length) (m := m) (f := f) hu
  rw [Nat.pow_succ,Nat.mul_comm _ (outL u)]
  exact conditional phys input hv hn hm hu hs hf (Nat.pow_pos hl)
    (finite_repair hv inj loopless hm hs hc hl)
end Transfer


namespace Transfer
open JointCover Fabric Host Paper SparseHost
variable {V E : Type} [DecidableEq E] [DecidableEq V]
    {phys : E → V × V} {H : List E} {L C W : Nat}

/-- Distinct edges can be counted by taking any list covering the cut.
In particular an active vertex must have at least W/C distinct incident edges. -/
theorem active_degree (host : OffDiagonal phys H 1 W L C)
    {e : E} (he : e ∈ H) {v : V} (hend : (phys e).1 = v ∨ (phys e).2 = v)
    (hd : (phys e).1 ≠ (phys e).2) (cut : List E)
    (cover : ∀ a ∈ H, (phys a).1 = v ∨ (phys a).2 = v → a ∈ cut) :
    W ≤ cut.length*C := by
  have hw : OffDiagonal phys H 1 (1*W) L C := by simpa
  have hload : ∀ x, load phys [e] x ≤ 1 := by
    intro x
    simp only [load,incident,mcons,mnil,Nat.add_zero]
    split <;> decide
  obtain ⟨p,hp⟩ := replicated hw (by simp : [e].Nodup)
    (by intro a ha; simpa [List.mem_singleton.mp ha] using he)
    (by intro a ha; simpa [List.mem_singleton.mp ha] using hd) hload
  let side := fun x => decide (x = v)
  have cross : ∀ a ∈ [e], crosses side (phys a) := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    rcases hend with ha|ha
    · subst v; simp [crosses,side,Ne.symm hd]
    · subst v; simp [crosses,side,hd]
  have cut_ok : ∀ a ∈ H, crosses side (phys a) → a ∈ cut := by
    intro a ha hc
    apply cover a ha
    by_cases hx : (phys a).1 = v
    · exact .inl hx
    · right
      by_cases hy : (phys a).2 = v
      · exact hy
      · exact False.elim (hc (by simp [side,hx,hy]))
  simpa using cut_bound hp (by simp) cross cut_ok

/-- The algebra below exposes the dependence on the growing parameter. -/
theorem size_formula (n f m u : Nat) :
    sparsity n f m u =
      n * capacity n f m u * hops u * (((scales u+1)*(scales u+1))*(2*m*m)+1) := by
  have aux (a b c d e : Nat) : a*b*(c*d*e) + a*c*e = a*c*e*(b*d+1) := by
    rw [Nat.mul_add (a*c*e) (b*d) 1,Nat.mul_one]
    have h : a*b*(c*d*e) = a*c*e*(b*d) := by ac_rfl
    exact congrArg (fun z => z+a*c*e) h
  exact aux n ((scales u+1)*(scales u+1)) (SparseHost.capacity n f m u) (2*m*m) (hops u)
end Transfer

