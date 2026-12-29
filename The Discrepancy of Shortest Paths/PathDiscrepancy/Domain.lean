import PathDiscrepancy.Connected
import PathDiscrepancy.Join

/-! Work on the actual finite vertex subtype of a drawing. Every path
and every signing on a restriction are transported through the inclusion. -/
namespace PathDiscrepancy.Domain
open Finset Ordered
variable {V : Type*} [DecidableEq V] {K : Finset V}
variable {a : V → V → Prop} {b : K → K → Prop}

theorem represent (p : List V) (sub : p.toFinset ⊆ K) :
    ∃ q : List K, q.map Subtype.val = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons x t ih =>
    rw [List.toFinset_cons,insert_subset_iff] at sub
    obtain ⟨q,rfl⟩ := ih sub.2
    exact ⟨⟨x,sub.1⟩::q,rfl⟩

omit [DecidableEq V] in
theorem reaches (x y : K) (edge : ∀ u v : K, b u v ↔ a u v)
    (ends : ∀ u v, a u v → v ∈ K)
    (h : Reach a x y) : Reach b x y := by
  obtain ⟨p,h⟩ := h
  induction p using List.twoStepInduction generalizing x with
  | nil => simp [route] at h
  | singleton u =>
    have e : x = y := Subtype.ext ((Option.some.inj h.1).symm.trans (Option.some.inj h.2.1))
    subst y
    exact .refl _ _
  | cons_cons u v p _ ih =>
    have e : u = x.val := Option.some.inj h.1
    subst u
    obtain ⟨uv,rest⟩ := List.isChain_cons_cons.mp h.2.2
    let z : K := ⟨v,ends _ _ uv⟩
    exact (ih z z ⟨rfl,h.2.1,rest⟩).pre ((edge x z).mpr uv)

variable {R : Type*} [CommRing R]

omit [DecidableEq V] in
theorem included_cost (w : V → V → R) (p : List K) :
    cost w (p.map Subtype.val) = cost (fun u v : K => w u v) p := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons u v t _ ih =>
    change w u v + cost w ((v::t).map Subtype.val) = w u v + _
    rw [ih]

omit [DecidableEq V] in
theorem included [LinearOrder R] {w : V → V → R} {x y : V} {p : List V} {q : List K}
    (edge : ∀ u v : K, b u v ↔ a u v)
    (h : uniqueSimple a w x y p) (eq : q.map Subtype.val = p) :
    ∃ s t : K, uniqueSimple b (fun u v : K => w u v) s t q := by
  subst p
  have head := h.1.1
  have last := h.1.2.1
  rw [List.head?_map] at head
  rw [List.getLast?_map] at last
  cases hs : q.head? with
  | none => simp [hs] at head
  | some s =>
    cases ht : q.getLast? with
    | none => simp [ht] at last
    | some t =>
      have e : s.val = x := by simpa [hs] using head
      have f : t.val = y := by simpa [ht] using last
      subst x y
      refine ⟨s,t,⟨hs,ht,?_⟩,h.2.1.of_map _,?_⟩
      · exact ((List.isChain_map _).mp h.1.2.2).imp (fun {_ _} g => (edge _ _).mpr g)
      intro r hr nr ne
      have g : route a s t (r.map Subtype.val) :=
        ⟨by rw [List.head?_map,hr.1]; rfl,by rw [List.getLast?_map,hr.2.1]; rfl,
         (List.isChain_map _).mpr (hr.2.2.imp (fun {_ _} k => (edge _ _).mp k))⟩
      rw [← included_cost,← included_cost]
      exact h.2.2 _ g (nr.map Subtype.val_injective) (fun e => ne (List.map_injective_iff.mpr
        Subtype.val_injective e))

theorem restriction {I : Type*} {P : Finset I} {n B : ℕ}
    (p : I → List V) (q : I → List K)
    (eq : ∀ i ∈ P, (q i).map Subtype.val = p i)
    (h : lowerWitness P K (fun i => (p i).toFinset) n B) :
    lowerWitness P univ (fun i => (q i).toFinset) n B := by
  obtain ⟨Y,hy,low⟩ := h
  let Z : Finset K := univ.filter (fun x => x.val ∈ Y)
  have set : Z.image Subtype.val = Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    exact fun hx => mem_image.mpr ⟨⟨x,hy hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  refine ⟨Z,subset_univ _,?_⟩
  intro c
  let d := fun x => if h : x ∈ K then c ⟨x,h⟩ else false
  obtain ⟨i,hi,lb⟩ := low d
  refine ⟨i,hi,?_⟩
  have ans : linearAnswer Y (p i).toFinset d = linearAnswer Z (q i).toFinset c := by
    rw [← eq i hi,← set,linearAnswer,linearAnswer,sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro x _
    have mem : x.val ∈ ((q i).map Subtype.val).toFinset ↔ x ∈ (q i).toFinset := by
      simp only [List.mem_toFinset,List.mem_map]
      exact ⟨fun ⟨y,m,e⟩ => Subtype.ext e ▸ m,fun m => ⟨x,m,rfl⟩⟩
    simp only [incidence,mem,d,x.property,↓reduceDIte]
  rwa [← ans]

end PathDiscrepancy.Domain
