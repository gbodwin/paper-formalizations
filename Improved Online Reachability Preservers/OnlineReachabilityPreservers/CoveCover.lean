import OnlineReachabilityPreservers.CoveSplit
import OnlineReachabilityPreservers.ShorePalette
import OnlineReachabilityPreservers.RowBandExceptions

/-! Each short return can be handled either by an excluded row at
either end, or by incompatible requests at a shared coordinate. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
variable {K : Type} [Fintype K] [DecidableEq K]

def Hit (E : Fin p → Fin n → Finset (Fin p)) (i : Fin p) (x y : Fin n)
    (a : List (Fin p)) : Prop :=
  ∃ j ∈ a, j ∈ E i x ∨ j ∈ E i y

structure Cover (src sel : Family n p) (W k b h : ℕ)
    (E : Fin p → Fin n → Finset (Fin p)) (S : Fin p → Fin n → Finset K)
    (g : Fin p → Fin n → K → Fin 3) : Prop where
  sub : ∀ i, (sel i).Sublist (src i)
  off : ∀ i x, i ∉ E i x
  size : ∀ i x, (E i x).card ≤ h
  few : ∀ i, ∀ x ∈ sel i, (S i x).card ≤ b
  guard : ∀ i, ∀ x ∈ sel i, ∀ y ∈ sel i, ∀ a, Return src W k i x y a →
    Hit E i x y a ∨ ∃ t ∈ S i x, t ∈ S i y ∧ g i x t ≠ g i y t

variable {E : Fin p → Fin n → Finset (Fin p)} {S : Fin p → Fin n → Finset K}
  {g : Fin p → Fin n → K → Fin 3}

theorem Cover.select (c : Cover src sel W k b h E S g) (ss : ∀ i, (src i).Nodup)
    (ph : 0 < h) :
    ∃ active kept : Family n p, (∀ i, (active i).Sublist (src i)) ∧
      (∀ i, (kept i).Sublist (active i)) ∧ mass sel ≤ (3^b * (4*h)) * mass kept ∧
      Apart active W k (fun i => (kept i).toFinset) := by
  obtain ⟨f,tinted,sub,pay,matchTint⟩ := Shore.choose_tints sel
    (fun i => (c.sub i).nodup (ss i)) S g c.few
  obtain ⟨kept,inc,cost,apart⟩ := cut_incidence Prod.fst
    (fun i => (sub i).nodup ((c.sub i).nodup (ss i))) ph
    (fun a => E a.1 a.2) (fun a => c.off a.1 a.2) (fun a => c.size a.1 a.2)
  let active (i : Fin p) := if kept i = [] then [] else src i
  have back (i) : (active i).Sublist (src i) := by unfold active; split <;> simp
  have live {i x} (on : x ∈ kept i) : active i = src i := by
    simp only [active,List.ne_nil_of_mem on,↓reduceIte]
  refine ⟨active,kept,back,?_,?_,?_⟩
  · intro i
    unfold active
    split
    · rename_i eq; rw [eq]
    exact (inc i).trans ((sub i).trans (c.sub i))
  · rw [mul_assoc]
    exact pay.trans (Nat.mul_le_mul_left _ cost)
  intro i x hx y hy a trouble
  have ox := List.mem_toFinset.mp hx
  have oy := List.mem_toFinset.mp hy
  have tx := (inc i).subset ox
  have ty := (inc i).subset oy
  obtain ⟨rev,lt,path,nd,other,len⟩ := trouble
  unfold SourceAudit.BeforeIn at rev
  unfold block at lt
  rw [live ox] at rev lt
  rcases c.guard i x ((sub i).subset tx) y ((sub i).subset ty) a
      ⟨rev,lt,path.lift ss back,nd,other,len⟩ with ⟨j,on,bad⟩|⟨t,l,r,ne⟩
  · obtain ⟨u,hu⟩ := path.active on
    have nonempty : kept j ≠ [] := by
      intro e
      simp [active,e] at hu
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact bad.elim (apart i x ox j z hz) (apart i y oy j z hz)
  exact ne ((matchTint i x tx t l).symm.trans (matchTint i y ty t r))

end OnlineReachabilityPreservers.Cove
