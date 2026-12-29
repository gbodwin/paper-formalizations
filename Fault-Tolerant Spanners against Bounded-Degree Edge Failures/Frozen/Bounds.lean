prelude
import Pad
/-! Choose the virtual capacity and depth from the graph and host parameters. -/
namespace Bounds
open JointCover Fabric Grid Pad
variable {J E V : Type} {f m u C L q h W : Nat}

theorem upward {r : Nat} (hr : 0 < r) : ∃ p, r ≤ 2^p ∧ 2^p ≤ r*2 := by
  have aux : ∀ i : Nat, i < 2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ]
      generalize 2^i = z at ih ⊢
      omega
  suffices h : ∀ s, r ≤ 2^s → ∃ p, r ≤ 2^p ∧ 2^p ≤ r*2 from
    h r (Nat.le_of_lt (aux r))
  intro s
  induction s with
  | zero => intro h; exact ⟨0,h,by change 1 ≤ r*2; omega⟩
  | succ s ih =>
    intro h
    by_cases he : r ≤ 2^s
    · exact ih he
    · exact ⟨s+1,h,by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 (Nat.le_of_not_ge he)⟩

def depth (u : Nat) := 5*u
def cost (u : Nat) := 2*depth u
def demand (m u C : Nat) := m*(C*cost u)
def target (f m u C : Nat) := max (m^4) (f*demand m u C)
def budget (q f m u C : Nat) := q*(2*(depth u*(target f m u C*2 + target f m u C*2)))

variable [DecidableEq V] [DecidableEq J] [DecidableEq E]
  {phys : E → V × V} {G : List E} {vs : List V} {js : List J} {ts : J → List V}

/-- Geometric conditions only. No virtual graph, router or embedding is supplied. -/
structure Neighborhood (phys : E → V × V) (G : List E) (js : List J)
    (ts : J → List V) (q h : Nat) : Prop where
  unique : js.Nodup
  nodes : ∀ j, (ts j).Nodup
  nonempty : ∀ j, 0 < (ts j).length
  coverage : ∀ e ∈ G, ∃ j ∈ js, (phys e).1 ∈ ts j ∧ (phys e).2 ∈ ts j
  count : ∀ v, mass js (fun j => if v ∈ ts j then 1 else 0) ≤ q
  short : ∀ j ∈ js, ∀ x ∈ ts j, ∀ y ∈ ts j, AtMost phys G h (x,y)

omit [DecidableEq J] [DecidableEq E] in
theorem nodes_bound (hv : ∀ v, v ∈ vs) (xs : List V) (hn : xs.Nodup) :
    xs.length ≤ vs.length := by
  have h := charge (used := xs) (fun x _ => hv x) (oneHit hn) (fun _ => 1)
  simpa only [mconst,Nat.mul_one] using h

omit [DecidableEq J] [DecidableEq E] in
theorem calibrate (hv : ∀ v, v ∈ vs)
    (geo : Neighborhood phys G js ts q h)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u)) (f C : Nat) :
    ∃ b, ∃ B : Clusters J V b (depth u),
      Geometry phys G js B q h ∧ f*demand m u C ≤ b ∧
        q*(2*(depth u*(b+b))) ≤ budget q f m u C := by
  have hm' : 0 < m := by omega
  have hbase : m^4 ≤ target f m u C := Nat.le_max_left _ _
  obtain ⟨p,hl,hu⟩ := upward (Nat.lt_of_lt_of_le (Nat.pow_pos hm') hbase)
  have hfit : vs.length ≤ (2^p)^(depth u) := by
    apply Nat.le_trans hsize
    rw [show 20*u = 4*depth u by unfold depth; omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hbase hl) _
  let B : Clusters J V (2^p) (depth u) :=
    ⟨ts, geo.nodes, geo.nonempty,
      fun j => Nat.le_trans (nodes_bound hv _ (geo.nodes j)) hfit, ⟨p,rfl⟩⟩
  refine ⟨2^p,B,⟨geo.unique,?_,?_,geo.short⟩,Nat.le_trans (Nat.le_max_right _ _) hl,?_⟩
  · intro e he
    obtain ⟨j,hj,hx,hy⟩ := geo.coverage e he
    exact ⟨j,hj,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx,decide_eq_true hy⟩⟩
  · intro v
    simpa [present,member,B] using geo.count v
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hu hu)))

theorem calibrated_embedding (hv : ∀ v, v ∈ vs)
    (geo : Neighborhood phys G js ts q h) (host : AllShort phys G h W L C)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u)) (hw : budget q f m u C ≤ W) :
    ∃ H : List E, (∀ e ∈ H, e ∈ G) ∧ H.length ≤ vs.length * budget q f m u C * L ∧
      ∀ F : List E, (∀ e ∈ F, e ∈ G) → (∀ v, load phys F v ≤ f) →
      ∃ p, Routes phys phys F H (demand m u C) (2*depth u*L) (C*cost u) p := by
  obtain ⟨_,B,hg,hk,hb⟩ := calibrate hv geo hm hsize f C
  obtain ⟨H,hs,hl,hr⟩ := padded_embedding B hv hg host (Nat.le_trans hb hw) hk
  exact ⟨H,hs,Nat.le_trans hl (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hb)),hr⟩


theorem calibrated_conditional (K : List E) (hv : ∀ v, v ∈ vs)
    (geo : Neighborhood phys G js ts q h) (host : AllShort phys G h W L C)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u)) (hw : budget q f m u C ≤ W)
    (hf : 1 ≤ f) (hc : 0 < C*cost u) (hl : 1 ≤ 2*depth u*L)
    {ell : Nat} (hell : 1 ≤ ell)
    (rigid : Rigidity phys (demand m u C) (2*depth u*L) (C*cost u) ell) :
    ∃ H : List E, H.length ≤ K.length + vs.length * budget q f m u C * L ∧
      FaultSpanner phys (K ++ G) H f (2*depth u*L*ell) := by
  obtain ⟨H,hs,hsize,hr⟩ := calibrated_embedding hv geo host hm hsize hw
  have hd : 1 ≤ demand m u C := Nat.mul_pos (by omega) hc
  refine ⟨K ++ H,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add_left hsize _
  · exact append_kept K (fault_transfer hf hd hell hs hr rigid) (Nat.mul_pos hl hell)

theorem calibrated_finite (K : List E) (hv : ∀ v, v ∈ vs)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (geo : Neighborhood phys G js ts q h) (host : AllShort phys G h W L C)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u)) (hw : budget q f m u C ≤ W)
    (hf : 1 ≤ f) (hc : 0 < C*cost u) (hl : 1 ≤ 2*depth u*L) :
    ∃ H : List E, H.length ≤ K.length + vs.length * budget q f m u C * L ∧
      FaultSpanner phys (K ++ G) H f ((2*depth u*L)^(40*u+2)) := by
  obtain ⟨_,B,hg,hk,hb⟩ := calibrate hv geo hm hsize f C
  obtain ⟨H,hs,hr⟩ := padded_transfer B K hv inj hg host (Nat.le_trans hb hw) hm hsize hk hf hc hl
  exact ⟨H,Nat.le_trans hs (Nat.add_le_add_left
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hb)) _),hr⟩
end Bounds

