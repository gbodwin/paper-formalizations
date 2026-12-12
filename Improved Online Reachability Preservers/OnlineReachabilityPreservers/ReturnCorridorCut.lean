import OnlineReachabilityPreservers.ReturnCorridor
import OnlineReachabilityPreservers.DetourLayer

/-! Sample the source and the destination of a short return separately.
The first restriction protects all chosen outgoing routes, and the second
restriction protects incoming routes inside the surviving system. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor
open Finset
variable {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V] {h : ℕ}

def Directed (outgoing : Bool) (rows : I → List V) (x y : V) (a : List I) : Prop :=
  if outgoing then Route rows x y a else Route rows y x a

/-- The priority can be measured in a larger system than the one we sample. -/
theorem sample (rows : I → List V) (ss : ∀ i, (rows i).Nodup) (pos : 0 < h)
    (outgoing : Bool) (priority : I → V → ℕ) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*h*∑ i, (kept i).length ∧
      ∀ i x, x ∈ kept i → ∃ y a, y ∈ rows i ∧ Directed outgoing rows x y a ∧
        a.Nodup ∧ i ∉ a ∧ a.length ≤ h ∧ (∀ j ∈ a, kept j = []) ∧
        ∀ z b, z ∈ rows i → Directed outgoing rows x z b →
          b.Nodup → i ∉ b → b.length ≤ h → priority i y ≤ priority i z := by
  classical
  let reaches (i : I) (x y : V) (a : List I) :=
    Directed outgoing rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ h
  have pick (i : I) (x : V) : ∃ y a, reaches i x y a ∧
      ∀ z b, z ∈ rows i → reaches i x z b → y ∈ rows i ∧ priority i y ≤ priority i z := by
    let targets := (rows i).toFinset.filter fun y => ∃ a, reaches i x y a
    by_cases ne : targets.Nonempty
    · obtain ⟨y,hy,best⟩ := exists_min_image targets (priority i) ne
      obtain ⟨mem,a,ha⟩ := mem_filter.mp hy
      exact ⟨y,a,ha,fun z b hz hb => ⟨List.mem_toFinset.mp mem,
        best z (mem_filter.mpr ⟨List.mem_toFinset.mpr hz,b,hb⟩)⟩⟩
    have here : Directed outgoing rows x x [] := by
      cases outgoing <;> exact Route.nil x
    exact ⟨x,[],⟨here,by simp,by simp,by simp⟩,
      fun z b hz hb => (ne ⟨z,mem_filter.mpr ⟨List.mem_toFinset.mpr hz,b,hb⟩⟩).elim⟩
  choose land labels valid best using pick
  let bad (e : I × V) := (labels e.1 e.2).toFinset
  obtain ⟨kept,sub,mass,cut⟩ := cut_incidence Prod.fst ss pos bad
    (fun e m => (valid e.1 e.2).2.2.1 (List.mem_toFinset.mp m))
    (fun e => (List.toFinset_card_le _).trans (valid e.1 e.2).2.2.2)
  refine ⟨kept,sub,mass,?_⟩
  intro i x hx
  have here : Directed outgoing rows x x [] := by cases outgoing <;> exact Route.nil x
  have on := (best i x x [] ((sub i).subset hx) ⟨here,by simp,by simp,by simp⟩).1
  obtain ⟨r,nd,off,len⟩ := valid i x
  refine ⟨_,_,on,r,nd,off,len,?_,fun z b hz path unique skip size =>
    (best i x z b hz ⟨path,unique,skip,size⟩).2⟩
  exact fun j m => List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
    cut i x hx j z hz (List.mem_toFinset.mpr m)

end OnlineReachabilityPreservers.Detour.Corridor
