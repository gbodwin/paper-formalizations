import OnlineReachabilityPreservers.SpliceReturns

/-! The core is used for intersection bounds. All returns, including
a reversal of two consecutive steps, take place in the original paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset Cascade Detour OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k : ℕ} {rows src : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)} {i j : Fin p} {x y z : Fin n}

structure Core (rows src : Fin p → List (Fin n)) (k : ℕ) : Prop extends Base rows k where
  original : BridgeFree (Before src) k
  project : ∀ ⦃i x y⦄, Before rows i x y → Before src i x y

structure Leg (rows src : Fin p → List (Fin n)) (T : Fin p → Finset (Fin n))
    (r : ℕ) (i : Fin p) (x y : Fin n) : Prop where
  live : (T i).Nonempty
  step : Before rows i x y
  back : ∃ a A, Before src i a x ∧ Route src y a A ∧ A.Nodup ∧
    A.length ≤ r ∧ ∀ l ∈ A, T l = ∅

namespace Leg
variable (h : Core rows src k)
include h

theorem go (e : Leg rows src T r i x y) : Trip src T T x y [i.val+2] 1 :=
  .single e.live (h.project e.step)

theorem flip (e : Leg rows src T r i x y) (u) (xu : x = u ∨ Before rows i x u) :
    Trip src T T y u [0,i.val+2] (r+1) := by
  obtain ⟨a,A,ax,path,nd,len,off⟩ := e.back
  have au : Before src i a u := by
    rcases xu with rfl|step
    · exact ax
    exact ⟨ax.1,(h.project step).2.1,ax.2.2.trans (h.project step).2.2⟩
  have part : Trip src T T y a [0] r := by
    intro _
    exact ⟨_,path,nd,len,fun l m => by simp [ticket,off l m]⟩
  exact part.join (.single e.live au)

theorem pair (e : Leg rows src T r i x y) (f : Leg rows src T r j y z)
    (budget : 2*r+2 ≤ k) (u) (xu : x = u ∨ Before rows i x u) :
    Trip src T T z u [0,j.val+2,i.val+2] (r+1+(r+1)) := by
  intro labels
  have ij : i ≠ j := by rintro rfl; simp at labels
  obtain ⟨a,A,ax,pA,nA,lA,dA⟩ := e.back
  obtain ⟨b,B,by',pB,nB,lB,dB⟩ := f.back
  have au : Before src i a u := by
    rcases xu with rfl|step
    · exact ax
    exact ⟨ax.1,(h.project step).2.1,ax.2.2.trans (h.project step).2.2⟩
  have ay : Before src i a y := ⟨ax.1,(h.project e.step).2.1,ax.2.2.trans (h.project e.step).2.2⟩
  have forward : Route src a z [i,j] := .cons ay (.single (h.project f.step))
  have avoid {L : List (Fin p)} (dead : ∀ l ∈ L, T l = ∅) : i ∉ L ∧ j ∉ L :=
    ⟨fun m => e.live.ne_empty (dead i m),fun m => f.live.ne_empty (dead j m)⟩
  obtain ⟨ai,aj⟩ := avoid dA
  obtain ⟨bi,bj⟩ := avoid dB
  obtain ⟨E,path,nd,sub⟩ := pB.splice h.original (.single by') pA forward
    (List.nodup_append_comm.mpr (by simp [nB,bi,bj,ij]))
    (List.nodup_append_comm.mpr (by simp [nA,ai,aj,ij]))
    (List.nodup_append_comm.mpr (by simp [nB,bj]))
    (by simp [nA,aj]) (by simp;omega)
  have off : i ∉ E := fun m => (show i ∉ B ++ [j] ++ A by simp [ai,bi,ij]) (sub.subset m)
  refine ⟨_,path.append (.single au),List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,nd⟩),?_,?_⟩
  · have le := sub.length_le
    simp only [List.length_append,List.length_singleton] at le ⊢
    omega
  intro l m
  rcases List.mem_append.mp m with hit|last
  · have mem := sub.subset hit
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (left|rfl)|right
    · simp [ticket,dB _ left]
    · simp [ticket,f.live]
    simp [ticket,dA _ right]
  obtain rfl := List.mem_singleton.mp last
  simp [ticket,e.live]

end Leg
end OnlineReachabilityPreservers.Crossing
