prelude
import Neighborhood
namespace SparseHost
open JointCover Fabric Host Bounds Pad Paper
variable {V E A J : Type} {phys : E → V × V} {g : A → V × V}
    {D : List A} {G H : List E} {vs : List V}
    {L C h k W m u f q b T : Nat}

variable [DecidableEq E]

/-- Select exactly one walk for every named request without increasing congestion. -/
theorem select_paths [DecidableEq A] (hn : D.Nodup)
    {p : Plan A E} (hp : Routes g phys D H 1 L C p) :
    ∃ r, Embeds g phys D H L C r := by
  classical
  have hex : ∀ a, ∃ w, a ∈ D → (a,w) ∈ p := by
    intro a
    by_cases ha : a ∈ D
    · apply Classical.byContradiction
      intro no'
      have hz : mass p (fun j => hit a j.1) = mass p (fun _ => 0) := by
        apply list_congr
        intro j hj
        have he : j.1 ≠ a := by
          intro eq
          exact no' ⟨j.2,fun _ => by rw [← eq]; exact hj⟩
        simp [hit,he]
      have h := hp.2.1 a ha
      rw [hz,mconst,Nat.mul_zero] at h
      exact Nat.not_succ_le_zero _ h
    · exact ⟨[],fun h => False.elim (ha h)⟩
  obtain ⟨r,hr⟩ := Classical.skolem.mp hex
  refine ⟨r,fun a ha => hp.1 _ (hr a ha),?_⟩
  intro e
  let w := fun a (j : A × List E) => if j.1 = a then mass j.2 (hit e) else 0
  rw [mjoin]
  calc
    _ ≤ mass D (fun a => mass p (w a)) := by
      apply mono
      intro a ha
      simpa [w] using summand (hr a ha) (w a)
    _ = mass p (fun j => mass D (fun a => w a j)) := swapMass D p w
    _ ≤ mass p (fun j => mass j.2 (hit e)) := by
      apply mono
      intro j _
      apply one_owner hn (j := j.1)
      · intro a _
        unfold w; split <;> simp
      · intro a _ h'
        simp [w,h']
    _ ≤ C := by
      have h' := hp.2.2 e
      unfold used at h'
      rw [mjoin] at h'
      exact h'

def liftJobs {X : Type} (b : X → List E) (p : Plan A X) : Plan A E :=
  p.map fun job => (job.1, job.2.flatMap b)

theorem lift_named {X : Type} [DecidableEq X] [DecidableEq A]
    {virt : X → V × V} {links : List X} {b : X → List E} {p : Plan A X}
    {d R c : Nat} (he : Embeds virt phys links G L C b)
    (hp : Routes g virt D links d R c p) :
    Routes g phys D (links.flatMap b) d (R*L) (C*c) (liftJobs b p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact lift_connects he (hp.1 j hj)
  · intro e h
    simpa [mass, liftJobs, Function.comp_def] using hp.2.1 e h
  · intro e
    have hs : ∀ a ∈ used p, a ∈ links := by
      intro a h
      obtain ⟨j, hj, ha⟩ := List.mem_flatMap.mp h
      exact (hp.1 j hj).2.2 a ha
    have hc := he.2 e
    rw [mjoin] at hc
    have heq : used (liftJobs b p) = (used p).flatMap b := by
      simp only [used, liftJobs, List.flatMap_map, List.flatMap_assoc]
    rw [heq, mjoin]
    exact Nat.le_trans (charge hs hp.2.2 _) (Nat.mul_le_mul_right c hc)


variable [DecidableEq V]

/-- Every short request in the input can be routed in the sparse output.
This includes simultaneous parallel requests with distinct names. -/
def Carries (phys : E → V × V) (G H : List E) (W L C : Nat) : Prop :=
  ∀ (A : Type) (g : A → V × V) (D : List A), D.Nodup →
    (∀ a ∈ D, AtMost phys G 1 (g a)) → (∀ v, load g D v ≤ W) →
    ∃ r, Embeds g phys D H L C r

theorem self_router (hs : H ⊆ G) (hc : Carries phys G H W L C) :
    OffDiagonal phys H 1 W L C :=
  fun A g D hn _ ha hl => hc A g D hn
    (fun a hm => enlarge hs (Nat.le_refl _) (ha a hm)) hl

theorem pre_stretch (hc : Carries phys G H W L C) (hw : 0 < W)
    (e : E) (he : e ∈ G) : AtMost phys H L (phys e) := by
  have hs : ∀ v, load phys [e] v ≤ W := by
    intro v
    simp only [load,incident,mcons,mnil,Nat.add_zero]
    split <;> omega
  obtain ⟨r,hr⟩ := hc E phys [e] (by simp)
    (by intro a ha; exact single_edge (by simpa [List.mem_singleton.mp ha] using he) (Nat.le_refl _)) hs
  exact ⟨_,hr.1 e (by simp)⟩

theorem sparse_router [DecidableEq J] (B : Clusters J V b T) {js : List J}
    (hv : ∀ v, v ∈ vs) (geo : Geometry phys G js B q h)
    (whole : ∀ x, ∃ j ∈ js, ∀ y, AtMost phys G 1 (x,y) → y ∈ B.nodes j)
    (host : OffDiagonal phys G h W L C) (hw : q*(2*(T*(b+b))) ≤ W) :
    ∃ H : List E, H ⊆ G ∧ H.length ≤ vs.length * (q*(2*(T*(b+b)))) * L ∧
    Carries phys G H b (2*T*L) (C*(2*T)) := by
  let cov := padded_cover B geo
  have hb := JointCover.budget cov.overlap cov.degree
  have hshort : ∀ a ∈ js.flatMap (links B), AtMost phys G h (physical B a) := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    exact cov.short j hj a ha
  obtain ⟨r,he⟩ := allow_loops host _ _ _ cov.unique hshort (fun v => Nat.le_trans (hb v) hw)
  refine ⟨(js.flatMap (links B)).flatMap r,?_,?_,?_⟩
  · intro e he'
    obtain ⟨a,ha,he'⟩ := List.mem_flatMap.mp he'
    exact (he.1 a ha).2.2 e he'
  · exact Nat.le_trans (length_budget (fun a ha => (he.1 a ha).2.1))
      (Nat.mul_le_mul_right L (supply_bound hv hb))
  · intro A g D hn hD hl
    classical
    have hcov : ∀ a ∈ D, ∃ j ∈ js, inside (member B j) (g a) = true := by
      intro a ha
      obtain ⟨j,hj,hj'⟩ := whole (g a).1
      exact ⟨j,hj,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (hj' _ (stay _ _ _ _)),decide_eq_true (hj' _ (hD a ha))⟩⟩
    have hp : ∀ j, ∃ p, j ∈ js →
        Routes g (physical B) (restrictTo g (member B j) D) (links B j) 1
          (2*T) (2*T) p := by
      intro j
      obtain ⟨p,hp⟩ := route_local (local_router B j g) hl
        (show b*1 ≤ b by simp)
      exact ⟨p,fun _ => hp⟩
    obtain ⟨plans,hplans⟩ := Classical.skolem.mp hp
    have hc' := combine cov.distinct cov.tagged hcov hplans
    exact select_paths hn (lift_named he hc')


/-- The cost of the virtual demand is at most linear in the number of routing rounds. -/
theorem linear {t : Nat} (ht : 0 < t) :
    Bounds.budget q f m u (t*L) ≤ Bounds.budget q f m u L * t := by
  have he : demand m u (t*L) = demand m u L*t := by unfold demand; ac_rfl
  have ha : target f m u (t*L) ≤ target f m u L*t := by
    apply Nat.max_le.mpr
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_mul_of_pos_right _ ht),?_⟩
    rw [he,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  unfold Bounds.budget
  rw [Nat.mul_assoc q _ t,Nat.mul_assoc 2 _ t,Nat.mul_assoc (depth u) _ t,Nat.add_mul]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have hx : target f m u (t*L)*2 ≤ target f m u L*2*t := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ha
  exact Nat.add_le_add hx hx

def iterations (n : Nat) := (n.log2+3)*2

theorem exponential (n : Nat) : n*iterations n < 2^(iterations n) := by
  have aux : ∀ j : Nat, (j+3)*2 ≤ 2^(j+3) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+3 = j+3+1 by omega,Nat.pow_succ]
      exact Nat.le_trans (by omega : (j+1+3)*2 ≤ (j+3)*2*2) (Nat.mul_le_mul_right _ ih)
  have h1 : n < 2^(n.log2+3) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  unfold iterations
  rw [Nat.pow_mul,Nat.pow_two]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega))
    (Nat.mul_le_mul_left _ (aux _))

def radius (u : Nat) := 8*depth u
def scales (u : Nat) := 20*u
def overlapCap (m u : Nat) := depth u * (m^2*m^2)
def hops (u : Nat) := span (radius u) (scales u)
def passes (n f m u : Nat) :=
  iterations (n * Bounds.budget (overlapCap m u) f m u (hops u))
def congestion (n f m u : Nat) := passes n f m u * hops u
def capacity (n f m u : Nat) :=
  Bounds.budget (overlapCap m u) f m u (congestion n f m u)
def sparsity (n f m u : Nat) :=
  allowance n (radius u) (scales u) m (capacity n f m u) + n*capacity n f m u*hops u
def outC (n f m u : Nat) := congestion n f m u * cost u
def outL (u : Nat) := 2*depth u*hops u
def outW (n f m u : Nat) := f*(m*outC n f m u)

theorem affordable (n f m u : Nat) :
    n*capacity n f m u < 2^(passes n f m u) := by
  have hp : 0 < passes n f m u := by unfold passes iterations; omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (linear hp))
  rw [← Nat.mul_assoc]
  exact exponential _

theorem positive {n : Nat} (hu : 0 < u) :
    0 < outC n f m u ∧ 0 < outL u := by
  have hd : 0 < depth u := Nat.mul_pos (by decide) hu
  have hh : 0 < hops u := by
    unfold hops span
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hu)
      (Nat.mul_pos (by decide) hd)) _
  have hc : 0 < cost u := by
    exact Nat.mul_pos (by decide) hd
  have hp : 0 < passes n f m u := by unfold passes iterations; omega
  exact ⟨Nat.mul_pos (Nat.mul_pos hp hh) hc,Nat.mul_pos (Nat.mul_pos (by decide) hd) hh⟩

omit [DecidableEq E] in
theorem whole_calibrate {cs : List (List V)}
    (hv : ∀ v, v ∈ vs)
    (geo : Neighborhood phys G (List.finRange cs.length) cs.get q h)
    (whole : ∀ x, Balls.Covers phys G cs x)
    (hm : 1 < m) (hs : vs.length ≤ m^(20*u)) (f C : Nat) :
    ∃ b, ∃ B : Clusters (Fin cs.length) V b (depth u),
      Geometry phys G (List.finRange cs.length) B q h ∧
      (∀ x, ∃ j ∈ List.finRange cs.length, ∀ y, AtMost phys G 1 (x,y) → y ∈ B.nodes j) ∧
      f*demand m u C ≤ b ∧ q*(2*(depth u*(b+b))) ≤ Bounds.budget q f m u C := by
  have hbase : m^4 ≤ target f m u C := Nat.le_max_left _ _
  obtain ⟨p,hl,hu⟩ := upward (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < m)) hbase)
  have hfit : vs.length ≤ (2^p)^(depth u) := by
    apply Nat.le_trans hs
    rw [show 20*u = 4*depth u by unfold depth; omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hbase hl) _
  let B : Clusters (Fin cs.length) V (2^p) (depth u) :=
    ⟨cs.get,geo.nodes,geo.nonempty,fun j => Nat.le_trans (nodes_bound hv _ (geo.nodes j)) hfit,
       ⟨p,rfl⟩⟩
  refine ⟨2^p,B,⟨geo.unique,?_,?_,geo.short⟩,?_,Nat.le_trans (Nat.le_max_right _ _) hl,?_⟩
  · intro e he
    obtain ⟨j,hj,hx,hy⟩ := geo.coverage e he
    exact ⟨j,hj,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx,decide_eq_true hy⟩⟩
  · intro v
    simpa [present,member,B] using geo.count v
  · intro x
    obtain ⟨c,hc,he⟩ := whole x
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨i,List.mem_finRange _,he⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hu hu)))

/-- Unconditional joint sparse host for arbitrary finite undirected inputs. -/
theorem sparse_decomposition (phys : E → V × V) (input : List E) (f : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u)) :
    ∃ K G H, Split input K G ∧ H ⊆ G ∧
      (K++H).length ≤ sparsity vs.length f m u ∧
      Carries phys G H (outW vs.length f m u) (outL u) (outC vs.length f m u) := by
  have hk : 0 < 20*u := Nat.mul_pos (by decide) hu
  have hh : 0 < radius u := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hu)
  obtain ⟨K,G,hsp,hK,host⟩ :=
    host_decomposition phys input hv (by omega : 0 < m) hk hs hh _ (affordable vs.length f m u)
  have hb : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
  have ht : 0 < depth u := Nat.mul_pos (by decide) hu
  have hs' : vs.length ≤ (m^2)^(2*depth u) := by
    rw [← Nat.pow_mul,show 2*(2*depth u)=20*u by unfold depth; omega]
    exact hs
  obtain ⟨cs,whole,geo⟩ := Balls.neighborhood phys G hv hn hb ht hs'
  obtain ⟨b,B,hg,hw,hb',hcap⟩ :=
    whole_calibrate hv geo whole hm hs f (congestion vs.length f m u)
  obtain ⟨H,hsub,hl,hc⟩ := sparse_router B hv hg hw host hcap
  refine ⟨K,G,H,hsp,hsub,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hK (Nat.le_trans hl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcap)))
  · intro A g D hD hd hl'
    exact hc A g D hD hd (fun v => Nat.le_trans (hl' v) hb')
end SparseHost

