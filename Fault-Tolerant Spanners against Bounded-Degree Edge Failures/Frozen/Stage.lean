prelude
import Implication

namespace Corrected
open JointCover Fabric Host SparseHost Bounds Pad Paper Grid
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {n f m u : Nat}

/-- The choices left to the procedure, with no reference to fault sets,
post-failure distances, rigidity bounds or final output size. -/
structure Stage (phys : E → V × V) (input : List E) (vs : List V) (f m u : Nat) where
  kept : List E
  residual : List E
  split : Split input kept residual
  stable : Stable phys residual vs (radius u) (scales u) m (capacity vs.length f m u)
  charge : kept.length ≤ allowance vs.length (radius u) (scales u) m (capacity vs.length f m u)
  z : Nat
  b : Nat
  B : Clusters (Fin z) V b (depth u)
  geo : Geometry phys residual (List.finRange z) B (overlapCap m u) (radius u)
  whole : ∀ x, ∃ j ∈ List.finRange z, ∀ y, AtMost phys residual 1 (x,y) → y ∈ B.nodes j
  loadbound : outW vs.length f m u ≤ b
  supply : overlapCap m u*(2*(depth u*(b+b))) ≤ capacity vs.length f m u
  route : Wire (Fin z) Word → List E
  embed : Embeds (physical B) phys ((List.finRange z).flatMap (links B)) residual
    (hops u) (congestion vs.length f m u) route
  idle : ∀ a, (physical B a).1 = (physical B a).2 → route a = []

namespace Stage
variable (w : Stage phys input vs f m u)

noncomputable def cluster (j : Fin w.z) := (links w.B j).flatMap w.route
noncomputable def core := ((List.finRange w.z).flatMap (links w.B)).flatMap w.route
noncomputable def output := input.filter (fun e => decide (e ∈ w.kept ++ w.core))

theorem union_eq : w.core = (List.finRange w.z).flatMap w.cluster := by
  rw [core,List.flatMap_assoc]; rfl

theorem singleton {j : Fin w.z} {x : V} (h : w.B.nodes j = [x]) :
    w.cluster j = [] := by
  have aux (l : List (Wire (Fin w.z) Word)) (hs : l ⊆ links w.B j) :
      l.flatMap w.route = [] := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨ha,hb⟩ := local_support w.B j a (hs List.mem_cons_self)
      rw [h,List.mem_singleton] at ha hb
      rw [List.flatMap_cons,w.idle a (ha.trans hb.symm),ih (fun _ hx =>
        hs (List.mem_cons_of_mem _ hx)),List.nil_append]
  exact aux _ (fun _ h => h)

theorem sub : w.core ⊆ w.residual := by
  intro e he
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp he
  exact (w.embed.1 a ha).2.2 _ h

theorem output_mem (e : E) : e ∈ w.output ↔ e ∈ w.kept ++ w.core := by
  simp only [output,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨(w.split e).mpr ?_,h⟩⟩
  exact List.mem_append.mpr ((List.mem_append.mp h).imp id (fun he => w.sub he))

theorem length_bound (hv : ∀ v, v ∈ vs) (nd : input.Nodup) :
    w.output.length ≤ sparsity vs.length f m u := by
  have hd : w.output.Nodup := nd.filter _
  have h := hd.length_le_of_subset (l₂ := w.kept ++ w.core) (fun e he => (w.output_mem e).mp he)
  rw [List.length_append] at h
  have cov := padded_cover w.B w.geo
  have hb := JointCover.budget cov.overlap cov.degree
  apply Nat.le_trans h
  refine Nat.add_le_add w.charge ?_
  exact Nat.le_trans (length_budget (fun a ha => (w.embed.1 a ha).2.1))
    (Nat.mul_le_mul_right _ (Nat.le_trans (supply_bound hv hb)
      (Nat.mul_le_mul_left _ w.supply)))

theorem route_residual (D : List E) (hs : ∀ e ∈ D, e ∈ w.residual)
    (hl : ∀ v, load phys D v ≤ f) :
    ∃ p, Routes phys phys D w.core (m*outC vs.length f m u)
      (outL u) (outC vs.length f m u) p := by
  obtain ⟨p,hp⟩ := route_cover (padded_cover w.B w.geo) hl w.loadbound hs
  exact ⟨_,lift_routes w.embed hp⟩

theorem survives (hv : ∀ v, v ∈ vs) (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u)) (hf : 0 < f) :
    FaultSpanner phys input w.output f ((outL u)^(40*u+2)) := by
  obtain ⟨hc,hl⟩ := positive (n := vs.length) (m := m) (f := f) hu
  have rig := finite_rigidity (phys := phys) (simple_size hv inj) hl (stopping hm hc hs)
  have sp := fault_transfer hf (Nat.mul_pos (by omega : 0 < m) hc)
    (Nat.pow_pos hl) (fun _ h => w.sub h) w.route_residual rig
  rw [Nat.mul_comm,← Nat.pow_succ] at sp
  have fin := Transfer.along_split w.split (append_kept w.kept sp (Nat.pow_pos hl))
  refine ⟨fun e he => fin.1 e ((w.output_mem e).mp he),?_⟩
  intro F hn hd x y t hp
  apply enlarge _ (Nat.le_refl _) (fin.2 F hn hd x y t hp)
  intro e he
  exact avoid_iff.mpr ((avoid_iff.mp he).imp ((w.output_mem e).mpr) id)
end Stage

theorem normalize {A : Type} {g : A → V × V} {G : List E} {D : List A}
    {r : A → List E} {L C : Nat} (he : Embeds g phys D G L C r) :
    ∃ r', Embeds g phys D G L C r' ∧ ∀ a, (g a).1 = (g a).2 → r' a = [] := by
  let use := fun a => decide ((g a).1 ≠ (g a).2)
  refine ⟨fun a => if use a then r a else [],⟨?_,?_⟩,?_⟩
  · intro a ha
    change Connects phys G L (g a) (if use a then r a else [])
    split
    next => exact he.1 a ha
    next h =>
      have heq : (g a).1 = (g a).2 := by simpa [use] using h
      exact ⟨by rw [heq]; exact .stay _,Nat.zero_le _,by simp⟩
  · intro e
    have h := he.2 e
    rw [mjoin] at h
    rw [filtered_paths,mjoin]
    exact Nat.le_trans (filter_mass D use _) h
  · intro a ha; simp [use,ha]

theorem realize (phys : E → V × V) (input : List E) (f : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hm : 1 < m) (hu : 0 < u)
    (hs : vs.length ≤ m^(20*u)) :
    Nonempty (Stage phys input vs f m u) := by
  have hk : 0 < 20*u := by omega
  have hh : 0 < radius u := by unfold radius depth; omega
  obtain ⟨K,G,hsp,hst,hK⟩ := decompose phys input vs (radius u) (scales u) m
    (capacity vs.length f m u) (by omega)
  have host := stable_router hv (by omega : 0 < m) hk hs hh hst _ (affordable vs.length f m u)
  have hb : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
  have ht : 0 < depth u := Nat.mul_pos (by decide) hu
  have hs' : vs.length ≤ (m^2)^(2*depth u) := by
    rw [← Nat.pow_mul,show 2*(2*depth u)=20*u by unfold depth; omega]
    exact hs
  obtain ⟨cs,whole,geo⟩ := Balls.neighborhood phys G hv hn hb ht hs'
  obtain ⟨b,B,hg,hw,hb',hcap⟩ :=
    whole_calibrate hv geo whole hm hs f (congestion vs.length f m u)
  have cov := padded_cover B hg
  have budget := JointCover.budget cov.overlap cov.degree
  have short : ∀ a ∈ (List.finRange cs.length).flatMap (links B),
      AtMost phys G (radius u) (physical B a) := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    exact cov.short j hj a ha
  obtain ⟨r,he⟩ := allow_loops host _ _ _ cov.unique short (fun v => Nat.le_trans (budget v) hcap)
  obtain ⟨r',he',hidle⟩ := normalize he
  exact ⟨⟨K,G,hsp,hst,hK,cs.length,b,B,hg,hw,hb',hcap,r',he',hidle⟩⟩

theorem Stage.bridge_kept (w : Stage phys input vs f m u) (hm : 1 < m) (hu : 0 < u)
    (hf : 0 < f) {side : V → Bool} {e : E}
    (mem : e ∈ input) (cross : crosses side (phys e))
    (sole : ∀ a ∈ input, crosses side (phys a) → a = e) :
    e ∉ w.residual ∧ e ∈ w.kept ∧ e ∈ w.output := by
  have sub : w.core ⊆ input := fun a ha => (w.split a).mpr (List.mem_append_right _ (w.sub ha))
  have hc := (positive (n := vs.length) (m := m) (f := f) hu).1
  obtain ⟨_,hl,hno,_⟩ := Literal.bridge_5_7 mem cross sole sub
    (show outC vs.length f m u < m*outC vs.length f m u by
      simpa using Nat.mul_lt_mul_of_pos_right hm hc)
  have no : e ∉ w.residual := by
    intro he
    obtain ⟨p,hp⟩ := w.route_residual [e] (by simpa) (fun v => Nat.le_trans (hl v) hf)
    exact hno _ p hp
  have hk := (List.mem_append.mp ((w.split e).mp mem)).resolve_right no
  exact ⟨no,hk,(w.output_mem e).mpr (List.mem_append_left _ hk)⟩

end Corrected
