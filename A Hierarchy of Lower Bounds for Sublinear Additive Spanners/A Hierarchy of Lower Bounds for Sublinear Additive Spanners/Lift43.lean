import Geodesic43
import Detour43
set_option autoImplicit false
open Detour43
open scoped Classical
namespace Hierarchy.Hop.Weighted
variable {V : Type} {G : Weighted V} {x y z : V} {n m k p q : ℕ} {a b : ℤ}
  {B : V → V → Prop} {H : Finset (V × V)}

def Paid (G : Weighted V) (B : V → V → Prop) (x y : V) (a : ℤ) (k p : ℕ) :=
  ∃ D : Finset (V × V), D.card ≤ k ∧ (∀ e ∈ D, B e.1 e.2) ∧
    ∀ H, D ⊆ H → ∃ i m, G.Hops H x y i m ∧ m ≤ p ∧ G.cost x y i = a

theorem Paid.flip (h : G.Paid B x y a k p) : G.Paid B y x a k p := by
  obtain ⟨D,c,l,r⟩ := h
  refine ⟨D,c,l,fun H s => ?_⟩
  obtain ⟨i,m,t,u,e⟩ := r H s
  obtain ⟨j,w,g⟩ := t.rev
  exact ⟨j,m,w,u,g.trans e⟩

theorem Paid.join (h : G.Paid B x y a k p) (g : G.Paid B y z b n q) :
    G.Paid B x z (a+b) (k+n) (p+q) := by
  obtain ⟨D,c,l,r⟩ := h
  obtain ⟨F,d,t,u⟩ := g
  refine ⟨D ∪ F,(Finset.card_union_le ..).trans (Nat.add_le_add c d),fun e f =>
    (Finset.mem_union.mp f).elim (l e) (t e),fun H s => ?_⟩
  obtain ⟨i,m,v,w,hv⟩ := r H (fun _ h => s (Finset.mem_union.mpr (Or.inl h)))
  obtain ⟨j,o,v',w',hw⟩ := u H (fun _ h => s (Finset.mem_union.mpr (Or.inr h)))
  exact ⟨_,_,.join v v',Nat.add_le_add w w',by rw [add_cost,hv,hw]⟩

namespace Line
variable (L : G.Line x y a) {i j : ℕ}
def delta (i j : ℕ) := |L.c j-L.c i|

theorem reverse (i j : ℕ) : L.delta j i = L.delta i j := abs_sub_comm ..

theorem diff (h : i ≤ j) (g : j ≤ L.len) : L.delta i j = L.c j-L.c i :=
  abs_of_nonneg (sub_nonneg.mpr (L.part h g).1)

theorem unit (hi : i ≤ L.len) (hj : j ≤ L.len) (h : Adj i j) :
    G.Unit (L.v i) (L.v j) (L.delta i j) := by
  rcases h with rfl|rfl
  · rw [L.diff (by omega) hj]
    exact L.step _ hj
  rw [L.reverse,L.diff (by omega) hi]
  exact (L.step _ hi).rev

theorem intrinsic (s : ∀ t, G.Path x y t → a ≤ G.cost x y t)
    (hi : i ≤ L.len) (hj : j ≤ L.len) :
    ∃ m, G.Shortest (L.v i) (L.v j) m ∧ G.cost (L.v i) (L.v j) m = L.delta i j := by
  have core (u v : ℕ) (h : u ≤ v) (g : v ≤ L.len) :
      ∃ m, G.Shortest (L.v u) (L.v v) m ∧ G.cost (L.v u) (L.v v) m = L.delta u v := by
    obtain ⟨m,w,e⟩ := (L.part h g).2
    rw [L.diff h g]
    exact ⟨m,⟨w,fun t q => e.le.trans (L.minimal h g s ⟨t,q,rfl⟩)⟩,e⟩
  rcases le_total i j with h|h
  · exact core i j h hj
  obtain ⟨m,w,e⟩ := core j i h hi
  obtain ⟨r,f,z⟩ := flipShortest w
  exact ⟨r,f,z.trans (e.trans (L.reverse i j))⟩

theorem sum {u : ℕ} (hi : i ≤ L.len) (hj : j ≤ L.len) (h : Between i u j) :
    L.delta i j = L.delta i u + L.delta u j := by
  rcases h with ⟨p,r⟩|⟨p,r⟩
  · rw [L.diff (p.trans r) hj,L.diff p (r.trans hj),L.diff r hj]
    omega
  rw [← L.reverse i j,← L.reverse i u,← L.reverse u j,L.diff (p.trans r) hi,
    L.diff r hi,L.diff p (r.trans hi)]
  omega

theorem pay (s : ∀ t, G.Path x y t → a ≤ G.cost x y t) (T : Trace L.len)
    (long : ∀ u v, Long T u v → B (L.v u) (L.v v)) (r : Route T i j k p)
    (hi : i ≤ L.len) (hj : j ≤ L.len) :
    G.Paid B (L.v i) (L.v j) (L.delta i j) k p := by
  induction r with
  | nil i => exact ⟨∅,by simp,by simp,fun _ _ => ⟨0,0,.nil _,le_rfl,by simp [delta,cost]⟩⟩
  | edge e =>
    refine ⟨∅,by simp,by simp,fun H _ => ?_⟩
    obtain ⟨w,t,h⟩ := ((L.unit hi hj e).step H).2
    exact ⟨w,1,t,le_rfl,h⟩
  | @jump i j e =>
    refine ⟨{(L.v i,L.v j)},by simp,by simpa using long i j e,fun H g => ?_⟩
    obtain ⟨m,w,f⟩ := L.intrinsic s hi hj
    exact ⟨m,1,.hop (Or.inl (g (by simp))) w,le_rfl,f⟩
  | flip _ ih => rw [L.reverse];exact (ih hj hi).flip
  | @join i u j _ _ _ _ e _ _ ih jh =>
    have hu : u ≤ L.len := by unfold Between at e;omega
    rw [L.sum hi hj e]
    exact (ih hi hu).join (jh hu hj)
  | more _ c d ih =>
    obtain ⟨D,h,l,r⟩ := ih hi hj
    refine ⟨D,h.trans c,l,fun H g => ?_⟩
    obtain ⟨u,v,t,w,e⟩ := r H g
    exact ⟨u,v,t,w.trans d,e⟩
end Line

def Converts (G : Weighted V) (B : V → V → Prop) (k : ℕ) :=
  ∀ x y n, G.Shortest x y n → G.Paid B x y (G.cost x y n) 2 (2*k+1)

def Sim (G : Weighted V) (H D : Finset (V × V)) (k : ℕ) :=
  ∀ x y, (x,y) ∈ H → ∀ n, G.Shortest x y n →
    ∃ t, G.Hops D x y n t ∧ t ≤ 2*k+1

theorem allocation (h : G.Converts B k) (H : Finset (V × V)) :
    ∃ D : Finset (V × V), D.card ≤ 2*H.card ∧ (∀ e ∈ D, B e.1 e.2) ∧
      ∀ F, D ⊆ F → G.Sim H F k := by
  have one (x y : V) : ∃ D : Finset (V × V), D.card ≤ 2 ∧ (∀ e ∈ D, B e.1 e.2) ∧
      ∀ F, D ⊆ F → ∀ n, G.Shortest x y n → ∃ t, G.Hops F x y n t ∧ t ≤ 2*k+1 := by
    by_cases s : ∃ n, G.Shortest x y n
    · obtain ⟨n,w⟩ := s
      obtain ⟨D,c,l,r⟩ := h x y n w
      refine ⟨D,c,l,fun F g m u => ?_⟩
      obtain ⟨j,t,v,b,e⟩ := r F g
      have eq := unique u w
      have : j=m := by unfold cost at e;omega
      exact ⟨t,this ▸ v,b⟩
    exact ⟨∅,by simp,by simp,fun _ _ n w => (s ⟨n,w⟩).elim⟩
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [Sim]⟩
  | @insert e H he ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨D,c,l,r⟩ := ih
    obtain ⟨A,b,u,w⟩ := one x y
    rw [Finset.card_insert_of_notMem he]
    refine ⟨A ∪ D,(Finset.card_union_le ..).trans (by omega),fun e f =>
      (Finset.mem_union.mp f).elim (u e) (l e),fun F g i j q => ?_⟩
    rcases Finset.mem_insert.mp q with z|z
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      exact w F (fun _ a => g (Finset.mem_union.mpr (Or.inl a)))
    exact r F (fun _ a => g (Finset.mem_union.mpr (Or.inr a))) i j z

theorem Sim.substitute {D : Finset (V × V)} (s : G.Sim H D k) (w : G.Hops H x y n p) :
    ∃ m, G.Hops D x y n m ∧ m ≤ (2*k+1)*p := by
  induction w with
  | nil => exact ⟨0,.nil _,by simp⟩
  | up e => exact ⟨1,.up e,by simp⟩
  | down e => exact ⟨1,.down e,by simp⟩
  | hop e g =>
    rw [mul_one]
    rcases e with e|e
    · exact s _ _ e _ g
    obtain ⟨t,u,f⟩ := flipShortest g
    obtain ⟨a,b,c⟩ := s _ _ e _ u
    obtain ⟨i,j,h⟩ := b.rev
    have eq := h.trans f
    unfold cost at eq
    exact ⟨a,by convert j using 1; omega,c⟩
  | join _ _ ih jh =>
    obtain ⟨i,p,u⟩ := ih
    obtain ⟨j,q,v⟩ := jh
    rw [Nat.mul_add]
    exact ⟨_,.join p q,Nat.add_le_add u v⟩

theorem convertHopset {β : ℕ} {ε : ℝ} (h : G.Converts B k) (r : G.Hopset H β ε) :
    ∃ D : Finset (V × V), D.card ≤ 2*H.card ∧ (∀ e ∈ D, B e.1 e.2) ∧
      G.Hopset D ((2*k+1)*β) ε := by
  obtain ⟨D,c,l,s⟩ := allocation h H
  refine ⟨D,c,l,fun x y n w => ?_⟩
  obtain ⟨i,j,p,b,e⟩ := r x y n w
  obtain ⟨m,f,a⟩ := (s D (by exact fun _ t => t)).substitute p
  exact ⟨i,m,f,a.trans (Nat.mul_le_mul_left _ b),e⟩
end Hierarchy.Hop.Weighted
