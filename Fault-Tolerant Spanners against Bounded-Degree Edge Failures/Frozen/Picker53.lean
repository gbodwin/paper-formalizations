prelude
import Series53
namespace Grow53
open Fabric JointCover Coordinate Event38 Duo47 Select49 Prose51 Repair52
variable {u x N t D β b r : Nat}

def choose (b r : Nat) (G : Graph N) :=
  (series id G (LocalGraph.vs N) b r (LocalGraph.vs N) (b*L N)).1

theorem build (G : List (LocalGraph.E N)) (hb : 4≤b) (hr : 0<r) (ord : N ≤ b^r) :
    let cs := choose b r G
    (∀ c ∈ cs, 0<c.length) ∧ Padded G (List.finRange cs.length) cs.get (b*L N) ∧
      Short G cs.get (List.finRange cs.length) (4*r) := by
  obtain ⟨cs,R,e,sh,rate,pad,m⟩ := series_ok id G LocalGraph.mem (LocalGraph.nd N)
    hr (show 0<b by omega) (LocalGraph.vs N) (by rwa [LocalGraph.size]) (b*L N)
  rw [LocalGraph.size] at rate
  have empty := List.length_eq_zero_iff.mp (eliminate hb rate)
  unfold choose
  rw [e]
  refine ⟨fun c hc => (sh _ hc).2.1,⟨Balls.distinct_indices _,fun i _ => (sh _ (cs.get_mem i)).1,?_,?_⟩,
    fun i _ => (sh _ (cs.get_mem i)).2.2⟩
  · intro v
    have e := m v
    unfold Balls.overlap at e
    rw [←Balls.indexed cs,mapMass] at e
    exact e
  · intro v
    obtain ⟨c,a,y⟩ := (pad v (LocalGraph.mem v)).resolve_left (by simp [empty])
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp a
    refine ⟨i,List.mem_finRange _,y _ (Host.stay _ _ _ _),?_⟩
    intro z e
    apply y
    rcases e with e|e
    · exact ⟨[(v,z)],.step _,by simp,by simpa⟩
    · exact ⟨[(z,v)],.flip (.step (z,v)),by simp,by simpa⟩


def concrete (D u x : Nat) : Picker N :=
  if D=16 then choose (x^6) (4*u) else choose (x^3) (8*u)

theorem certified (z : Scale N t (threshold N 1 D) u x) (ch : mode D β) :
    Valid (N:=N) (concrete D u x) D β u x ∧
    ∀ G : Graph N, ∀ c ∈ concrete D u x G, 0<c.length := by
  suffices s : ∀ G : Graph N, choices D β u x G (concrete D u x G) ∧
      ∀ c ∈ concrete D u x G, 0<c.length from ⟨fun G => (s G).1,fun G => (s G).2⟩
  intro G
  obtain ⟨_,a,_,b⟩ := covers z (terms N 1 D).2.1 G
  have d := z.large
  have h := z.two
  have el : L N ≤ x := Nat.le_trans (Nat.le_self_pow (by decide : 2≠0) _)
    (Nat.le_trans (terms N 1 D).2.1 z.big)
  have fit : x^6*L N ≤ 3*u*(x+1)^7 := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.pow_succ (x+1) 6]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  have pu : 0<u := by omega
  rcases ch with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨ne,pad,dia⟩ := build (b:=x^6) (r:=4*u) G
      (Nat.le_trans (by omega : 4≤x) (Nat.le_self_pow (by decide) _)) (by omega)
      (by rw [←Nat.pow_mul,show 6*(4*u)=24*u by omega];exact z.raised)
    rw [show 4*(4*u)=16*u by omega] at dia
    have k := Nat.le_trans (Nat.le_self_pow (by omega : 3*u≠0) _) a
    exact ⟨⟨_,Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _),Nat.le_min.mpr ⟨k,fit⟩,
      a,pad,dia⟩,ne⟩
  · obtain ⟨ne,pad,dia⟩ := build (b:=x^3) (r:=8*u) G
      (Nat.le_trans (by omega : 4≤x) (Nat.le_self_pow (by decide) _)) (by omega)
      (by rw [←Nat.pow_mul,show 3*(8*u)=24*u by omega];exact z.raised)
    rw [show 4*(8*u)=32*u by omega] at dia
    have k := Nat.le_trans (Nat.le_self_pow (by omega : 5*u≠0) _) b
    exact ⟨⟨_,Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _),Nat.le_min.mpr
      ⟨k,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))) fit⟩,
      b,pad,dia⟩,ne⟩
end Grow53
