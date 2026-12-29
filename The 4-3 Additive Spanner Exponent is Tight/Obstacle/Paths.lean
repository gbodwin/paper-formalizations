import Obstacle.Enumerate
namespace Obstacle
open AdditiveLB AdditiveLB.Base AdditiveLB.Exact

variable {U Q : Type} {k : ℕ} (B : Base U Q k) (r : Q × Q)

def chain (i : Fin (2*k)) : Arc U Q k :=
  if i.val%2 = 0 then X B r ⟨i.val/2,by omega⟩ else Y B r ⟨i.val/2,by omega⟩

def route := List.ofFn (chain B r)

theorem chain_spec (i : Fin (2*k)) : traverses B r (chain B r i) i.val := by
  obtain ⟨i,h⟩ := i
  obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' i
  · refine ⟨h,?_,?_⟩ <;>
      simp [chain,origin,dest,X,rho,show (2*j)%2 = 0 by omega,show (2*j+1)%2 = 1 by omega,
        show (2*j+1)/2 = j by omega,show (2*j+1+1)/2 = j+1 by omega]
  · refine ⟨h,?_,?_⟩ <;>
      simp [chain,origin,dest,Y,rho,show (2*j+1)%2 = 1 by omega,
        show (2*j+1+1)%2 = 0 by omega,show (2*j+1)/2 = j by omega,
        show (2*j+1+1)/2 = j+1 by omega,show (2*j+1+1+1)/2 = j+1 by omega]

theorem chain_unique (i : Fin (2*k)) (a : Arc U Q k) (h : traverses B r a i.val) :
    chain B r i = a := by
  obtain ⟨_,x,y⟩ := chain_spec B r i
  apply arc_id B
  unfold code
  rw [x,y,h.2.1,h.2.2]

theorem chain_injective : Function.Injective (chain B r) := by
  intro i j eq
  have hk : 0 < k := by have := i.isLt; omega
  have e := congrArg (origin B) eq
  rw [(chain_spec B r i).2.1,(chain_spec B r j).2.1] at e
  have h := congrArg (Exact.index B r) e
  rw [index_rho B r hk i i.isLt.le,index_rho B r hk j j.isLt.le] at h
  exact Fin.ext h

theorem route_spec : (route B r).length = 2*k ∧ (route B r).Nodup :=
  ⟨List.length_ofFn,List.nodup_ofFn.mpr (chain_injective B r)⟩

def turn (i : Fin (2*k-1)) : Node U Q k × Node U Q k :=
  (right (chain B r ⟨i.val,by omega⟩),left (chain B r ⟨i.val+1,by omega⟩))

def changes := List.ofFn (turn B r)

def edge {W : Type} (xy : W × W) := s(xy.1,xy.2)

theorem turn_sound (i : Fin (2*k-1)) : edge (turn B r i) ∈ turns B r :=
  ⟨_,_,i.val,chain_spec B r ⟨i.val,by omega⟩,chain_spec B r ⟨i.val+1,by omega⟩,rfl⟩

theorem changes_exact (e : Sym2 (Node U Q k)) :
    e ∈ (changes B r).map edge ↔ e ∈ turns B r := by
  rw [changes,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact turn_sound B r i
  · rintro ⟨a,b,i,ha,hb,rfl⟩
    let j : Fin (2*k-1) := ⟨i,by have := hb.1; omega⟩
    refine ⟨turn B r j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    unfold edge turn
    simp only [j,chain_unique B r ⟨i,ha.1⟩ a ha,chain_unique B r ⟨i+1,hb.1⟩ b hb]

theorem turn_injective :
    Function.Injective (fun z : (Q × Q) × Fin (2*k-1) ↦ edge (turn B z.1 z.2)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  change edge (turn B x i) = edge (turn B y j) at eq
  have same : x = y := by
    by_contra h
    exact Set.disjoint_left.mp (claim_three B x y h) (turn_sound B x i) (eq.symm ▸ turn_sound B y j)
  subst y
  rcases Sym2.eq_iff.mp eq with ⟨e,_⟩|⟨e,_⟩
  · have t := chain_injective B x (a₁ := ⟨i.val,by omega⟩) (a₂ := ⟨j.val,by omega⟩)
      (congrArg Prod.fst e)
    exact Prod.ext rfl (Fin.ext (congrArg (@Fin.val (2*k)) t))
  · exact absurd e (apart _ _)

def terminals (hk : 0 < k) :=
  (left (chain B r ⟨0,by omega⟩),right (chain B r ⟨2*k-1,by omega⟩))

theorem ends (hk : 0 < k) : terminals B r hk = (src B r hk,tgt B r hk) := by
  unfold terminals src tgt
  apply Prod.ext
  · simp [chain]
  · simp [chain,show (2*k-1)%2 = 1 by omega,show (2*k-1)/2 = k-1 by omega]

theorem terminal_injective (hk : 0 < k) :
    Function.Injective (fun q ↦ edge (terminals B q hk)) := by
  intro x y e
  change edge (terminals B x hk) = edge (terminals B y hk) at e
  rw [ends,ends] at e
  rcases Sym2.eq_iff.mp e with ⟨l,h⟩|⟨l,_⟩
  · exact Prod.ext (congrArg (fun a : Node U Q k ↦ a.1.2.1) l)
      (congrArg (fun a : Node U Q k ↦ a.1.2.1) h)
  · exact absurd l.symm (apart _ _)

end Obstacle
