prelude
import Reindex
namespace Mixed
open LocalGraph JointCover WalkMix Grid Fabric
variable {J U A F : Type} [DecidableEq A] [DecidableEq U] [DecidableEq F]
  {n : J → Nat} {v : ∀ j, V (n j) → U} {S : J → U → Bool} {phys : F → U × U}
  {G : List F} {js : List J} {q h a W N T : Nat} {j : J}

noncomputable instance labelEq (n : J → Nat) : DecidableEq (Label n) := Classical.typeDecidableEq _

def Local (phys : F → U × U) (v : ∀ j, V (n j) → U) (S : J → U → Bool)
    (j : J) (l : List (Label n)) (a W T N : Nat) :=
  (∀ z, load (ends v) l z ≤ present (S j) z * (a*(56*W))) ∧
  Router phys (ends v) (S j) l W (40*T+40*T) (costLimit N (40*T) 32)

theorem from_router (geo : ClusterLaw.Geometry phys G js v S q h a) (hj : j ∈ js)
    (lift : U → V (n j)) (hl : ∀ z, S j z = true → v j (lift z) = z)
    (tag : A → Label n) (inj : ∀ x y, tag x = tag y → x=y)
    (g : A → E (n j)) (eq : ∀ x, ends v (tag x) = Pad.via (v j) g x)
    (l : List A) (hd : ∀ z, load g l z ≤ 56*W)
    (hr : Router (Pad.via lift phys) g (fun _ => true) l W
      (40*T+40*T) (costLimit N (40*T) 32)) :
    Local phys v S j (l.map tag) a W T N := by
  constructor
  · intro z
    rw [← Nat.mul_assoc]
    apply Nat.le_trans _ (Pad.project_degree (v j) z (fun _ _ => ⟨mem _,mem _⟩) hd (geo.fibers j hj z))
    rw [load,mapMass,load]
    exact mono (fun x _ => by simp only [incident,eq];exact Nat.le_refl _)
  · exact reindex tag inj eq (Pad.project_router (v j) lift
      (fun z hz => ⟨rfl,hl z hz⟩) (Nat.le_refl _) (Nat.le_refl _) hr)

theorem node (geo : ClusterLaw.Geometry phys G js v S q h a) (hj : j ∈ js)
    (hw : 0 < W) (ht : 0 < T) (r : Eligible (n j) N W T)
    (f : ClusterLaw.Draw n) (cert : Test W T (f j)) :
    Local phys v S j (wires W f j) a W T N := by
  obtain ⟨lift,hl⟩ := geo.lift j hj
  have hp := r.1
  rw [wires,dite_eq_left hp]
  split
  · rename_i h'
    let B := tiny hp h'
    apply from_router geo hj lift hl _ (little_inj j hp h') (Pad.physical B) (fun _ => rfl)
    · intro z
      apply Nat.le_trans (Pad.local_degree B () z)
      have := (widths hw).2
      unfold present
      split <;> omega
    · have rt := Pad.local_router B () (Pad.via lift phys)
      intro ds hs hd
      have sub : ∀ e ∈ ds, inside (Pad.member B ()) (Pad.via lift phys e) = true := by
        intro e _
        simp [inside,Pad.member,B,tiny]
      obtain ⟨p,ok,hc,hb⟩ := rt ds sub (fun x => Nat.le_trans (hd x) (by have := (widths hw).1;omega))
      refine ⟨p,fun z hz => ⟨(ok z hz).1,Nat.le_trans (ok z hz).2.1 (by omega),(ok z hz).2.2⟩,
        hc,fun x => Nat.le_trans (hb x) ?_⟩
      unfold costLimit allowance cap bits;omega
  · rename_i h'
    have h₀ := Nat.le_of_not_gt h'
    obtain ⟨_,_,reg,s,ha⟩ := cert h₀
    apply from_router geo hj lift hl _ (big_inj j) id (fun _ => rfl)
    · exact fun z => Nat.le_trans (WalkMix.fits reg z) (by omega)
    · have hc := ClusterLaw.cost_le (T := 2*T) (r.2 h₀).order
      rw [show 20*(2*T)=40*T by omega] at hc
      have rr := WalkMix.router (universal hp reg s ha) (Pad.via lift phys)
      intro ds hs hd
      obtain ⟨p,ok,hc',hb⟩ := rr ds hs hd
      exact ⟨p,ok,hc',fun x => Nat.le_trans (hb x) hc⟩

theorem cover (geo : ClusterLaw.Geometry phys G js v S q h a)
    (hw : 0 < W) (ht : 0 < T) (r : ∀ j ∈ js, Eligible (n j) N W T)
    {f : ClusterLaw.Draw n} (cert : Pass W T js f) :
    Cover phys (ends v) G js S (wires W f) Sigma.fst q (a*(56*W)) h W
      (40*T+40*T) (costLimit N (40*T) 32) := by
  have per := fun j hj => node geo (j := j) hj hw ht (r j hj) f (cert j hj)
  refine ⟨geo.distinct,fun j _ => owner f j,uniqJoin geo.distinct Sigma.fst
    (distinct f) (owner f),geo.covers,?_,geo.overlap,fun j hj => (per j hj).1,fun j hj => (per j hj).2⟩
  intro j hj z hz
  have he := owner f j z hz
  subst j
  exact geo.diameter _ hj _ _
end Mixed
