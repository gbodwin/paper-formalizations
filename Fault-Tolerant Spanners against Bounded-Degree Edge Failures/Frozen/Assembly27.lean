prelude
import Rounds27
import Neighborhood
namespace Coordinate
open JointCover Fabric Moving
variable {A V : Type} [DecidableEq V] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}
variable {J : Type} {js : List J} {ts : J → List V} {vs : List V}
  {m t f R k c d : Nat} {S : J → V → Bool} {links : J → List A} {own : A → J}

def bill (n W q B H : Nat) := ((n*(q*W)).log2+1)*(q*B*H+H)

theorem allShort (hv : ∀ x, x ∈ vs) (nd : G.Nodup) (ex : Expands G W h s B)
    (hw : 0<W) (hp : 0<s*h) (q : Nat) :
    Pad.AllShort id G h (q*W) (s*h) (bill vs.length W q B (s*h)) := by
  intro A g
  exact derived hv nd ex hw hp Nat.lt_log2_self

def Output (G : List (V × V)) (N f d R c : Nat) :=
  ∃ Y : List (V × V), Y.Nodup ∧ Y ⊆ G ∧ Y.length ≤ N ∧
    (∀ F : List (V × V), F ⊆ G → (∀ v, load id F v ≤ f) →
        ∃ p, Routes id id F Y d R c p) ∧
    ∀ K : List (V × V), ∀ l : Nat, 1 ≤ l → Rigidity (@id (V × V)) d R c l →
      FaultSpanner id (K++G) (K++Y) f (R*l)

theorem make {N : Nat} {Y : List (V × V)}
    (nd : G.Nodup) (hf : 1≤f) (hd : 1≤d) (pr : 1≤R)
    (sub : Y ⊆ G) (z : Y.length ≤ N)
    (rt : ∀ D : List (V × V), (∀ e ∈ D, e ∈ G) → (∀ v, load id D v ≤ f) →
      ∃ p, Routes id id D Y d R c p) :
    Output G N f d R c := by
  let T := G.filter (fun e => decide (e ∈ Y))
  have a : T ⊆ G := List.filter_sublist.subset
  have b : T.Nodup := nd.filter _
  have e : T ⊆ Y := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have r : ∀ D : List (V × V), D ⊆ G → (∀ v, load id D v ≤ f) →
      ∃ p, Routes id id D T d R c p := by
    intro F u l
    obtain ⟨p,x,y,w⟩ := rt F (fun _ h => u h) l
    refine ⟨p,?_,y,w⟩
    intro j m
    obtain ⟨t,n,g⟩ := x j m
    exact ⟨t,n,fun i h => List.mem_filter.mpr ⟨sub (g i h),decide_eq_true (g i h)⟩⟩
  refine ⟨T,b,a,Nat.le_trans (b.length_le_of_subset e) z,r,?_⟩
  intro K l pl rig
  exact append_kept K (fault_transfer hf hd pl (fun _ h => a h)
    (fun D u => r D (fun {x} h => u x h)) rig) (Nat.mul_pos pr pl)

theorem finite {N : Nat} (hv : ∀ x, x ∈ vs)
    (hm : 1<m) (order : vs.length ≤ m^(20*t)) (pc : 0<c) (pr : 1≤R)
    (o : Output G N f (m*c) R c) :
    ∃ Y : List (V × V), Y.Nodup ∧ Y ⊆ G ∧ Y.length ≤ N ∧
      (∀ F : List (V × V), F ⊆ G → (∀ v, load id F v ≤ f) →
        ∃ p, Routes id id F Y (m*c) R c p) ∧
      ∀ K : List (V × V), FaultSpanner id (K++G) (K++Y) f (R^(40*t+2)) := by
  obtain ⟨Y,u,s,z,r,a⟩ := o
  refine ⟨Y,u,s,z,r,?_⟩
  intro K
  rw [Nat.pow_succ,Nat.mul_comm]
  exact a K _ (Nat.pow_pos pr) (finite_rigidity (simple_size hv (fun _ _ h => h))
    pr (stopping hm pc order))

theorem fixed [DecidableEq A] (hv : ∀ x, x ∈ vs) (nd : G.Nodup)
    (ex : Expands G W h s B) (hw : 0<W) (hp : 0<s*h)
    (cov : Cover id g G js S links own q W h k R c)
    (hf : 1≤f) (hd : 1≤d) (pr : 1≤R) (cap : f*d ≤ k) :
    let C := bill vs.length W q B (s*h)
    ∃ p, Embeds g id (js.flatMap links) G (s*h) C p ∧
      let Y := (js.flatMap links).flatMap p
      Y.length ≤ vs.length*(q*W)*(s*h) ∧
      (∀ F : List (V × V), F ⊆ G → (∀ v, load id F v ≤ f) →
        ∃ a, Routes id id F Y d (R*(s*h)) (C*c) a) ∧
      ∀ K : List (V × V), ∀ l : Nat, 1 ≤ l →
        Rigidity (@id (V × V)) d (R*(s*h)) (C*c) l →
        FaultSpanner id (K++G) (K++Y) f (R*(s*h)*l) := by
  intro C
  have b := budget cov.overlap cov.degree
  obtain ⟨p,e⟩ := allShort hv nd ex hw hp q _ g _ cov.unique (by
    intro a m;obtain ⟨j,v,u⟩ := List.mem_flatMap.mp m;exact cov.short _ v _ u) b
  let Y := (js.flatMap links).flatMap p
  have r (F : List (V × V)) (u : F ⊆ G) (z : ∀ v, load id F v ≤ f) :
      ∃ a, Routes id id F Y d (R*(s*h)) (C*c) a := by
    obtain ⟨a,v⟩ := route_cover cov z cap (fun _ t => u t)
    exact ⟨_,lift_routes e v⟩
  refine ⟨p,e,Nat.le_trans (length_budget (fun a m => (e.1 a m).2.1))
    (Nat.mul_le_mul_right _ (supply_bound hv b)),r,?_⟩
  intro K l pl rig
  apply append_kept K _ (Nat.mul_pos (Nat.mul_pos pr hp) pl)
  apply fault_transfer hf hd pl _ (fun D u => r D (fun {x} h => u x h)) rig
  intro i m
  obtain ⟨a,v,j⟩ := List.mem_flatMap.mp m
  exact (e.1 a v).2.2 i j
end Coordinate
