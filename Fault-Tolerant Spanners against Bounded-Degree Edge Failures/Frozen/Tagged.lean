prelude
import SparseFamily
namespace WalkMix
open LocalGraph JointCover Fabric Mixing Grid
variable {n W t Q : Nat} {f : State n} {U J A : Type}

theorem router (h : RoutesAll f W t Q) {A : Type} [DecidableEq A]
    (phys : A → V n × V n) : Router phys id (fun _ => true) (graph f) W (t+t) (costLimit n t Q) := by
  intro D _ hd
  let ends := fun a : A × Nat => phys a.1
  have hn : D.zipIdx.Nodup := by
    have hi : (D.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.Pairwise.imp (fun _eq h => _eq (congrArg Prod.snd h)) (List.pairwise_map.mp hi)
  have hl : Demand ends D.zipIdx W := by
    intro t v
    have aux : mass D.zipIdx (fun a => incident phys v a.1) ≤ W := by
      rw [← mapMass D.zipIdx Prod.fst (incident phys v),List.zipIdx_map_fst]
      exact hd v
    apply Nat.le_trans _ aux
    apply mono
    intro a _
    cases t <;> simp [ends,hit,incident] <;> split <;> simp_all
  obtain ⟨p,hp⟩ := h _ ends D.zipIdx hn hl
  refine ⟨D.zipIdx.map (fun a => (a.1,p a)),?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hp.1 b hb
  · intro e
    rw [mapMass]
    have eq := mapMass D.zipIdx Prod.fst (hit e)
    rw [List.zipIdx_map_fst] at eq
    exact Nat.le_of_eq eq
  · intro e
    rw [used,List.flatMap_map]
    exact hp.2 e
def wires (f : State n) (j : J) := (graph f).map (Prod.mk j)
def ends (v : J → V n → U) (a : J × E n) := (v a.1 a.2.1,v a.1 a.2.2)
theorem tagged (j : J) (e : J × E n) (h : e ∈ wires f j) : e.1 = j := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl
theorem tag_walk (j : J) {x y : V n} {p : List (E n)} (h : Trail id x y p) :
    Trail (Prod.snd : J × E n → E n) x y (p.map (Prod.mk j)) := by
  induction h with
  | stay => exact .stay _
  | step a => exact .step (j,a)
  | flip _ ih => exact .flip ih
  | join _ _ ih ih' => rw [List.map_append]; exact .join ih ih'

variable [DecidableEq J] [DecidableEq A] [DecidableEq U]
theorem labeled (h : RoutesAll f W t Q) (j : J) (phys : A → V n × V n) :
    Router phys Prod.snd (fun _ => true) (wires f j) W (t+t) (costLimit n t Q) := by
  intro D hs hd
  obtain ⟨p,ok,cover,cong⟩ := router h phys D hs hd
  let label := fun a : A × List (E n) => (a.1,a.2.map (Prod.mk j))
  refine ⟨p.map label,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨ht,hl,he⟩ := ok b hb
    refine ⟨tag_walk j ht,by simpa [label] using hl,?_⟩
    intro e hem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hem
    exact List.mem_map_of_mem (he z hz)
  · intro e
    rw [mapMass]; exact cover e
  · intro e
    apply Nat.le_trans _ (cong e.2)
    rw [used,mjoin,mapMass,used,mjoin]
    apply mono
    intro a _
    unfold label
    simp only [mapMass]
    apply mono
    intro z _
    by_cases hh : (j,z) = e
    · subst e; simp [hit]
    · simp [hit,hh]

variable {v : J → V n → U} {S : J → U → Bool} {phys : A → U × U}
    {G : List A} {js : List J} {q h a : Nat}

structure Geometry (phys : A → U × U) (G : List A) (js : List J)
    (v : J → V n → U) (S : J → U → Bool) (q h a : Nat) : Prop where
  distinct : js.Nodup
  covers : ∀ e ∈ G, ∃ j ∈ js, inside (S j) (phys e) = true
  overlap : ∀ z, mass js (fun j => present (S j) z) ≤ q
  diameter : ∀ j ∈ js, ∀ x y, AtMost phys G h (v j x,v j y)
  lift : ∀ j ∈ js, ∃ r : U → V n, ∀ z, S j z = true → v j (r z) = z
  fibers : ∀ j ∈ js, ∀ z, mass (vs n) (fun x => hit z (v j x)) ≤ present (S j) z * a

theorem cover (geo : Geometry phys G js v S q h a) (hn : 0 < n)
    (cert : Certificate W t Q f) :
    Cover phys (ends v) G js S (wires f) Prod.fst q (a*W) h W (t+t) (costLimit n t Q) := by
  obtain ⟨d,B,r,s,ha⟩ := cert
  have uniq (j : J) : (wires f j).Nodup := uniqMap (simple f) fun _ _ he => (Prod.mk.inj he).2
  refine ⟨geo.distinct,fun j _ => tagged j,uniqJoin geo.distinct Prod.fst uniq tagged,
    geo.covers,?_,geo.overlap,?_,?_⟩
  · intro j hj e he
    unfold ends
    rw [tagged j e he]
    exact geo.diameter j hj _ _
  · intro j hj z
    rw [← Nat.mul_assoc]
    apply Nat.le_trans _ (Pad.project_degree (g := id) (links := graph f) (v j) z
      (fun _ _ => ⟨mem _,mem _⟩) (fits r) (geo.fibers j hj z))
    rw [load,wires,mapMass]; exact Nat.le_refl _
  · intro j hj
    obtain ⟨lift,hl⟩ := geo.lift j hj
    apply Pad.rewrite_router _ (Pad.project_router (v j) lift (fun z hz => ⟨rfl,hl z hz⟩)
      (Nat.le_refl _) (Nat.le_refl _) (labeled (universal hn r s ha) j (Pad.via lift phys)))
    intro e he
    unfold ends
    rw [tagged j e he]
    rfl
end WalkMix
