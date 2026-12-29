prelude
import ClusterLaw
namespace ClusterLaw
open JointCover LocalGraph WalkMix Fabric Grid
variable {J U A F : Type} [DecidableEq J] [DecidableEq A] [DecidableEq U] [DecidableEq F]
  {n : J → Nat} {v : ∀ j, V (n j) → U} {S : J → U → Bool} {phys : F → U × U}
  {G : List F} {js : List J} {q h a W N T : Nat}
abbrev Tag (n : J → Nat) := Sigma fun j => E (n j)
def ends (v : ∀ j, V (n j) → U) (a : Tag n) := (v a.1 a.2.1,v a.1 a.2.2)
def wires (f : Draw n) (j : J) := (graph (f j)).map (fun e => (⟨j,e⟩ : Tag n))

omit [DecidableEq J] in
theorem tagged (f : Draw n) (j : J) (a : Tag n) (ha : a ∈ wires f j) : a.1 = j := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl
omit [DecidableEq J] [DecidableEq U] [DecidableEq A] in
theorem renamed {g : A → U × U} {k : Tag n → U × U} (p : A → Tag n)
    (he : ∀ e, k (p e) = g e) {x y : U} {l : List A} (hl : Trail g x y l) :
    Trail k x y (l.map p) := by
  induction hl with
  | stay => exact .stay _
  | step a => rw [← he]; exact .step (p a)
  | flip _ ih => exact .flip ih
  | join _ _ ih ih' => rw [List.map_append];exact .join ih ih'

omit [DecidableEq J] in
theorem injective (j : J) (x y : E (n j)) (he : (⟨j,x⟩ : Tag n) = ⟨j,y⟩) :
    x = y := eq_of_heq (Sigma.mk.inj he).2

theorem rename_router (f : Draw n) (j : J) {R c : Nat}
    (r : Router phys (Pad.via (v j) id) (S j) (graph (f j)) W R c) :
    Router phys (ends v) (S j) (wires f j) W R c := by
  intro ds hs hd
  obtain ⟨p,ok,hc,hb⟩ := r ds hs hd
  let tag : E (n j) → Tag n := fun e => ⟨j,e⟩
  let label := fun z : F × List (E (n j)) => (z.1,z.2.map tag)
  refine ⟨p.map label,?_,?_,?_⟩
  · intro z hz
    obtain ⟨b,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ht,hl,he⟩ := ok b ht
    refine ⟨renamed tag (fun _ => rfl) ht,by simpa [label] using hl,?_⟩
    intro e hem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hem
    exact List.mem_map_of_mem (he z hz)
  · intro e; rw [mapMass]; exact hc e
  · rintro ⟨i,e⟩
    rw [used,mjoin,mapMass]
    by_cases hi : i = j
    · subst i
      apply Nat.le_trans _ (hb e)
      rw [used,mjoin]
      apply mono;intro z _
      unfold label;simp only [mapMass]
      apply mono;intro w _
      by_cases hh : tag w = ⟨j,e⟩
      · rw [injective j w e hh];simp [hit,tag]
      · simp [hit,hh]
    · have he (b : E (n j)) : tag b ≠ ⟨i,e⟩ := fun h => hi (congrArg Sigma.fst h.symm)
      simp only [label,mapMass,hit,he,↓reduceIte,mconst,Nat.mul_zero,Nat.zero_le]

theorem cost_le {n' : Nat} (hn : n' ≤ N) :
    costLimit n' (20*T) 32 ≤ costLimit N (20*T) 32 := by
  have hl : n'.log2 ≤ N.log2 := by
    by_cases h : n' = 0
    · subst n';exact Nat.zero_le _
    exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (Nat.lt_of_le_of_lt hn Nat.lt_log2_self))
  unfold costLimit allowance cap bits
  omega
structure Geometry (phys : F → U × U) (G : List F) (js : List J)
    (v : ∀ j, V (n j) → U) (S : J → U → Bool) (q h a : Nat) : Prop where
  distinct : js.Nodup
  covers : ∀ e ∈ G, ∃ j ∈ js, inside (S j) (phys e) = true
  overlap : ∀ z, mass js (fun j => present (S j) z) ≤ q
  diameter : ∀ j ∈ js, ∀ x y, AtMost phys G h (v j x,v j y)
  lift : ∀ j ∈ js, ∃ r : U → V (n j), ∀ z, S j z = true → v j (r z) = z
  fibers : ∀ j ∈ js, ∀ z, mass (vs (n j)) (fun x => hit z (v j x)) ≤ present (S j) z * a

theorem cover (geo : Geometry phys G js v S q h a)
    (r : ∀ j ∈ js, TraceBound.LogRange (n j) N W T)
    {f : Draw n} (cert : Pass W T js f) :
    Cover phys (ends v) G js S (wires f) Sigma.fst q (a*W) h W (20*T+20*T) (costLimit N (20*T) 32) := by
  have uniq (j : J) : (wires f j).Nodup :=
    uniqMap (simple (f j)) (injective j)
  refine ⟨geo.distinct,fun j _ => tagged f j,uniqJoin geo.distinct Sigma.fst uniq (tagged f),
    geo.covers,?_,geo.overlap,?_,?_⟩
  · intro j hj e he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    exact geo.diameter j hj _ _
  · intro j hj z
    obtain ⟨_,_,reg,_⟩ := cert j hj
    rw [← Nat.mul_assoc]
    apply Nat.le_trans _ (Pad.project_degree (g := id) (links := graph (f j)) (v j) z
      (fun _ _ => ⟨mem _,mem _⟩) (WalkMix.fits reg) (geo.fibers j hj z))
    rw [load,wires,mapMass];exact Nat.le_refl _
  · intro j hj
    obtain ⟨lift,hl⟩ := geo.lift j hj
    obtain ⟨_,_,reg,s,ha⟩ := cert j hj
    obtain ⟨_,w,_⟩ := (r j hj).setup
    have hn : 0 < n j := by have := w.low;omega
    apply rename_router
    exact Pad.project_router (v j) lift (fun z hz => ⟨rfl,hl z hz⟩)
      (Nat.le_refl _) (cost_le (r j hj).order)
      (WalkMix.router (universal hn reg s ha) (Pad.via lift phys))
end ClusterLaw
