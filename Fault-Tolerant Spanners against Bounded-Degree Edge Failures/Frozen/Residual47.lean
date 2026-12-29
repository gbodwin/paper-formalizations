prelude
import Cover47
namespace Duo47
open JointCover LocalGraph Event38 ClusterLaw Fabric Corrected
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G input K : List F} {js : List J} {q h W a T N L c D : Nat} {f : Draw n}
 {p : Paths n F} {b : Tag n → List F} {H : J → List F}

def pieces (G : List F) (f : Draw n) (p : Paths n F) (b : Tag n → List F) :=
  fun i => piece G (f i) (p i) (fun e => b ⟨i,e⟩)

omit [DecidableEq U] [DecidableEq J] in
theorem project (hb : Embeds (ends v) phys (labels js f) G L D b) (i : J) (hi : i ∈ js) :
    Mapped phys (v i) G (f i) L D (fun e => b ⟨i,e⟩) := by
  constructor
  · intro e he
    exact hb.1 ⟨i,e⟩ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩)
  · intro e
    apply Nat.le_trans _ (hb.2 e)
    rw [labels,List.flatMap_assoc,mjoin js]
    have z := summand hi (fun j => mass ((wires f j).flatMap b) (hit e))
    rw [wires,List.flatMap_map] at z
    exact z

omit [DecidableEq U] [DecidableEq J] in
theorem support (hb : Embeds (ends v) phys (labels js f) G L D b) :
    (labels js f).flatMap b ⊆ js.flatMap (pieces G f p b) := by
  intro e he
  obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
  obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact List.mem_flatMap.mpr ⟨i,hi,mem_piece.mpr (.inr
    (LocalGraph.support (project hb i hi) (List.mem_flatMap.mpr ⟨x,hx,he⟩)))⟩

structure Service (phys : F → U × U) (G : List F) (js : List J) (v : ∀ i, V (n i) → U)
    (W a T L c D N : Nat) (H : J → List F) : Prop where
  each : ∀ i ∈ js, Event38.Quality phys (v i) G (H i) W a T L c
  total : (js.flatMap H).length ≤ mass js n * W * L
  residual : ∀ (A : List F) (fault d : Nat), (∀ e ∈ A, e ∈ G) →
    (∀ x, load phys A x ≤ fault) → fault*d ≤ floorLoad W a →
    ∃ r, Routes phys phys A (js.flatMap H) d (80*T*L) (D*cost N T) r

theorem service (geo : ClusterLaw.Geometry phys G js v S q h 1)
    (order : ∀ i ∈ js, n i ≤ N) (ready : allReady js W a T f)
    (nd : G.Nodup) (inj : ∀ i ∈ js, ∀ x y, v i x = v i y → x = y)
    (hp : ∀ i ∈ js, Mapped phys (v i) G (f i) L c (p i))
    (hb : Embeds (ends v) phys (labels js f) G L D b) :
    Service phys G js v W a T L c D N (pieces G f p b) := by
  have ok (i : J) (hi : i ∈ js) := pair_quality (ready i hi) nd (inj i hi) (hp i hi) (project hb i hi)
  refine ⟨ok,?_,?_⟩
  · rw [List.length_flatMap,← mscale,← mscale]
    exact mono fun i hi => (ok i hi).size
  · intro A fault d hs hl hk
    obtain ⟨r,hr⟩ := route_cover (cover geo order ready) hl hk hs
    have h' := lift_routes hb hr
    exact ⟨_,fun x hx => ⟨(h'.1 x hx).1,(h'.1 x hx).2.1,fun _ he =>
      support hb ((h'.1 x hx).2.2 _ he)⟩,h'.2⟩

omit [DecidableEq J] in
theorem stretch {nodes : List U} {m t fault : Nat}
    (geo : ClusterLaw.Geometry phys G js v S q h 1)
    (ok : Service phys G js v W a T L c D N H)
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hn : nodes.length ≤ m^(20*t))
    (hk : fault*(m*(D*cost N T)) ≤ floorLoad W a)
    (hf : 1 ≤ fault) (hc : 0 < D*cost N T) (hr : 1 ≤ 80*T*L) :
    Rounding.result phys input (unite input K (js.flatMap H)) fault
      ((80*T*L)^(40*t+2)) (K.length + nodes.length*(q*W)*L) := by
  have rigid := finite_rigidity (phys := phys) (simple_size hv inj) hr (stopping hm hc hn)
  have sub : js.flatMap H ⊆ G := by
    intro e he
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact (ok.each i hi).sub he
  have sp := fault_transfer hf (Nat.mul_pos (by omega : 0 < m) hc)
    (Nat.pow_pos hr) (fun _ he => sub he) (fun A hs hl => ok.residual A _ _ hs hl hk) rigid
  rw [Nat.mul_comm,← Nat.pow_succ] at sp
  obtain ⟨u,s,z⟩ := join_output split nd sp (Nat.pow_pos hr)
  refine ⟨u,s,Nat.le_trans z (Nat.add_le_add_left (Nat.le_trans ok.total ?_) _)⟩
  rw [← Nat.mul_assoc nodes.length]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (orders geo hv))
end Duo47
