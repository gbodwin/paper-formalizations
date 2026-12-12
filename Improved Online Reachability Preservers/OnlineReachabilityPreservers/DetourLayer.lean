import OnlineReachabilityPreservers.DetourRoute
import OnlineReachabilityPreservers.BlockSampleChoice

/-! One restriction reserves a short reverse route for every surviving cycle step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset BlockSample
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows kept : I → List V} {h : ℕ}

/-- Each active step which lies on a short cycle can be reversed
using only its own row and rows inactive after this restriction. -/
def Layer (rows kept : I → List V) (h : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before kept i x y → Route kept y x a →
    a.Nodup → i ∉ a → a.length ≤ h →
    ∃ b, Route rows y x b ∧ b.Nodup ∧ b.length ≤ h+1 ∧
      ∀ j ∈ b, j = i ∨ kept j = []

theorem cut_incidence [Fintype I] [Fintype V] {K : Type*} [Fintype K] [DecidableEq K] (key : I × V → K)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h)
    (bad : I × V → Finset K) (off : ∀ a, key a ∉ bad a) (size : ∀ a, (bad a).card ≤ h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*h*∑ i, (kept i).length ∧
      ∀ i x, x ∈ kept i → ∀ j z, z ∈ kept j → key (j,z) ∉ bad (i,x) := by
  classical
  let U := pieceIncidences rows univ
  have hr : 0 < 2*h := by omega
  let T (f : K → Fin (2*h)) := U.filter fun a => survives hr (key a) (bad a) f
  have few : 2*(∑ a ∈ U, (bad a).card) ≤ 2*h*U.card := by
    have s := sum_le_sum (s := U) (fun a _ => size a)
    rw [sum_const,smul_eq_mul,mul_comm U.card] at s
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ s
  have existsCut : ∃ f, U.card ≤ 4*h*(T f).card := by
    by_contra! low
    let _ : NeZero (2*h) := ⟨hr.ne'⟩
    have s := sum_lt_sum_of_nonempty (univ_nonempty (α := K → Fin (2*h))) (fun f _ => low f)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card _)] at s
    have total := expected_keep hr U key bad (fun a _ => off a) few
    rw [← mul_assoc,show 2*2 = 4 by decide] at total
    exact s.not_ge total
  obtain ⟨f,gain⟩ := existsCut
  let kept (i : I) := (rows i).filter fun x => decide ((i,x) ∈ T f)
  have sub (i : I) : (kept i).Sublist (rows i) := List.filter_sublist
  have mem (i : I) (x : V) : x ∈ kept i ↔ (i,x) ∈ T f := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨(mem_pieceIncidences.mp (mem_filter.mp h).1).2,h⟩⟩
  refine ⟨kept,sub,?_,?_⟩
  · have eq : pieceIncidences kept univ = T f := by
      ext ⟨i,x⟩
      simp [mem_pieceIncidences,mem]
    rw [← pieceIncidences_card ss,← pieceIncidences_card (fun i => (sub i).nodup (ss i)),eq]
    exact gain
  intro i x on j z hz badj
  exact (mem_filter.mp ((mem i x).mp on)).2.2 _ badj (mem_filter.mp ((mem j z).mp hz)).2.1

/-- The chosen detour depends on the arrival incidence, independently
of which surviving step and complementary route are under consideration. -/
theorem reserve [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*h*∑ i, (kept i).length ∧
      ∃ (land : I → V → V) (labels : I → V → List I),
        (∀ i x, Route rows x (land i x) (labels i x)) ∧ (∀ i x, (labels i x).length ≤ h) ∧
        ∀ ⦃i x y a⦄, Before kept i x y → Route kept y x a →
          a.Nodup → i ∉ a → a.length ≤ h →
          land i y ∈ rows i ∧ (rows i).idxOf (land i y) ≤ (rows i).idxOf x ∧
          (labels i y).Nodup ∧ i ∉ labels i y ∧ (labels i y).length ≤ h ∧
          ∀ j ∈ labels i y, kept j = [] := by
  classical
  let reach (i : I) (x y : V) (a : List I) :=
    Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ h
  have pick (i : I) (x : V) : ∃ y a, reach i x y a ∧
      ∀ z b, z ∈ rows i → reach i x z b → y ∈ rows i ∧ (rows i).idxOf y ≤ (rows i).idxOf z := by
    let targets := (rows i).toFinset.filter fun y => ∃ a, reach i x y a
    by_cases e : targets.Nonempty
    · obtain ⟨y,hy,least⟩ := exists_min_image targets (rows i).idxOf e
      obtain ⟨on,a,ok⟩ := mem_filter.mp hy
      exact ⟨y,a,ok,fun z b hz r => ⟨List.mem_toFinset.mp on,
        least z (mem_filter.mpr ⟨List.mem_toFinset.mpr hz,b,r⟩)⟩⟩
    exact ⟨x,[],⟨.nil _,by simp,by simp,by simp⟩,fun z b hz r =>
      (e ⟨z,mem_filter.mpr ⟨List.mem_toFinset.mpr hz,b,r⟩⟩).elim⟩
  choose land labels valid least using pick
  let bad (a : I × V) := (labels a.1 a.2).toFinset
  obtain ⟨out,sub,mass,inactive⟩ := cut_incidence Prod.fst ss pos bad
    (fun a h => (valid a.1 a.2).2.2.1 (List.mem_toFinset.mp h))
    (fun a => (List.toFinset_card_le _).trans (valid a.1 a.2).2.2.2)
  refine ⟨out,sub,mass,land,labels,fun i x => (valid i x).1,fun i x => (valid i x).2.2.2,?_⟩
  intro i x y a xy route nd avoid size
  have hx := (sub i).subset xy.1
  obtain ⟨hit,le⟩ := least i y x a hx ⟨route.lift ss sub,nd,avoid,size⟩
  obtain ⟨_,simple,off,short⟩ := valid i y
  refine ⟨hit,le,simple,off,short,?_⟩
  intro j m
  exact List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
    inactive i y xy.2.1 j z hz (List.mem_toFinset.mpr m)

theorem layer_exists [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*h*∑ i, (kept i).length ∧ Layer rows kept h := by
  obtain ⟨out,sub,mass,land,labels,routes,_,spec⟩ := reserve rows ss pos
  refine ⟨out,sub,mass,?_⟩
  intro i x y a xy route nd avoid size
  have hx := (sub i).subset xy.1
  obtain ⟨hit,le,simple,off,short,dead⟩ := spec xy route nd avoid size
  have back := routes i y
  rcases le.eq_or_lt with eq|lt
  · have e := (List.idxOf_inj hit).mp eq
    rw [e] at back
    exact ⟨_,back,simple,by omega,fun j m => Or.inr (dead j m)⟩
  have step : Before rows i (land i y) x := ⟨hit,hx,lt⟩
  refine ⟨_,back.append (.single step),List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,simple⟩),
    by simp [short],?_⟩
  intro j m
  rcases List.mem_append.mp m with inOld|last
  · exact Or.inr (dead j inOld)
  exact Or.inl (List.mem_singleton.mp last)

end OnlineReachabilityPreservers.Detour
