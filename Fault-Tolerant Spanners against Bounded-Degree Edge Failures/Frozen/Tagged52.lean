prelude
import Star52
namespace Repair52
open JointCover Coordinate Event38 Select49 ClusterLaw Duo47 LocalGraph
variable {J U F : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
 {n : J → Nat} {v : ∀ i, V (n i) → U} {S : J → U → Bool} {phys : F → U × U}
 {G : List F} {js : List J} {q Q h W a T N M c k m t : Nat} {f : Draw n} {vs : List U}

def changeOut {A B C : Type} (s : B → C) : Sum A B → Sum A C
  | .inl x => .inl x
  | .inr y => .inr (s y)

def bundle (phys : F → U × U) (G : List F) (v : ∀ i, V (n i) → U) (js : List J)
    (f : Draw n) (h k t : Nat) :=
  changeOut (fun b => pieces G f (fun i e => b ⟨i,e⟩) b)
    (run phys G (ends v) (labels js f) h k t)

theorem tagged (hv : ∀ z, z ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (ge : Geometry phys G js v S q h 1)
    (inj : ∀ i ∈ js, ∀ x y, v i x = v i y → x = y) (nd : G.Nodup)
    (num : ∀ i ∈ js, n i≤N) (ready : allReady js W a T f)
    (pq : 0<q) (le : q≤Q) (rate : vs.length*(Q*W)<2^t)
    (high : t*Host.span h k≤c) (fit : Host.span h k ≤ M) :
    branch (bundle phys G v js f h k t) (fun Z => Pay phys G Z vs h k m (Q*W))
      (Good phys v G js S q W a T M c N) := by
  have cov := cover ge num ready
  have l (x) : load (ends v) (labels js f) x ≤ Q*W :=
    Nat.le_trans (JointCover.budget cov.overlap cov.degree x) (Nat.mul_le_mul_right _ le)
  have sh : ∀ z ∈ labels js f, AtMost phys G h (ends v z) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    exact cov.short i hi _ hz
  have off : ∀ z ∈ labels js f, (ends v z).1 ≠ (ends v z).2 := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    intro eq
    exact Nat.ne_of_lt (edge_order he).1 (congrArg Fin.val (inj i hi _ _ eq))
  have r := solve (D:=labels js f) hv hm hk sz cov.unique off l sh t rate
  unfold bundle
  cases b : run phys G (ends v) (labels js f) h k t with
  | inl cut => rw [b] at r;exact r
  | inr a' =>
    rw [b] at r
    have orig : Embeds (ends v) phys (labels js f) G (Host.span h k) (t*Host.span h k) a' := r
    have cheap (d : Nat) (e : c≤d) : Embeds (ends v) phys (labels js f) G M (round d) a' :=
      ⟨fun i hi => ⟨(orig.1 i hi).1,Nat.le_trans (orig.1 i hi).2.1 fit,(orig.1 i hi).2.2⟩,
        fun z => Nat.le_trans (orig.2 z) (Nat.le_trans high (Nat.le_trans e (by unfold round;omega)))⟩
    have joint := cheap (2*q*c) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) pq))
    exact ⟨service ge num ready nd inj (fun i hi => project (cheap c (Nat.le_refl _)) i hi) joint,
      simultaneous ge num ready joint⟩
end Repair52
