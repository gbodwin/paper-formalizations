import PathDiscrepancy.Bypass
import PathDiscrepancy.Erase

/-! Suppress unretained vertices along arbitrary simple paths, including paths
which reverse horizontal direction at retained junctions. -/
namespace PathDiscrepancy.Grid
open Finset Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {E : Finset Edge}
variable {p q r : Site C} {e f : Edge} {B D : Site C → Prop}

theorem Protected.contract (g : Protected ψ E K) (W : R) {s t : Site C}
    (hs : s ∈ K) (ht : t ∈ K) {v : List (Site C)} (sub : ∀ x ∈ K, B x)
    (h : route (network E ψ B) s t v) (nd : v.Nodup) :
    route (compressed E ψ K) s t (retain K v) ∧
    cost (tariff W) (retain K v) = cost (tariff W) v := by
  generalize len : v.length = n
  induction n using Nat.strong_induction_on generalizing s B v with
  | h n ih =>
    cases v with
    | nil => simp [route] at h
    | cons x xs =>
      have eq : x = s := Option.some.inj h.1
      subst s
      cases xs with
      | nil =>
        rw [show retain K [x] = [x] by simp [retain,hs]]
        exact ⟨⟨rfl,h.2.1,.singleton _⟩,rfl⟩
      | cons y ys =>
        have tail := tail_route h
        have a := (List.isChain_cons_cons.mp h.2.2).1
        by_cases hy : y ∈ K
        · obtain ⟨hr,c⟩ := ih (y::ys).length (by simp only [List.length_cons] at len ⊢; omega)
            hy sub tail nd.tail rfl
          have xy : compressed E ψ K x y := a.restrict sub hs hy
          rw [show retain K (x::y::ys) = x::retain K (y::ys) by simp [retain,hs]]
          rw [show retain K (y::ys) = y::retain K ys by simp [retain,hy]] at hr c ⊢
          exact ⟨⟨rfl,by rw [List.getLast?_cons_cons,hr.2.1],
            List.isChain_cons_cons.mpr ⟨xy,hr.2.2⟩⟩,congrArg (tariff W x y + ·) c⟩
        cases ys with
        | nil =>
          have eq : y = t := Option.some.inj tail.2.1
          exact (hy (eq.symm ▸ ht)).elim
        | cons z zs =>
          have b := (List.isChain_cons_cons.mp tail.2.2).1
          have nx := (List.nodup_cons.mp nd).1
          have ny := (List.nodup_cons.mp nd.tail).1
          have ne : x ≠ z := fun eq => nx (by simp [eq])
          obtain ⟨xz,price⟩ := g.bypass hy a b ne W
          have tr := tail_route tail
          have rest : (z::zs).IsChain (network E ψ (dropSite B y)) := by
            apply List.IsChain.imp_of_mem_imp _ tr.2.2
            intro u v hu hv uv
            exact uv.drop (fun e => ny (e ▸ hu)) (fun e => ny (e ▸ hv))
          have shorter : route (network E ψ (dropSite B y)) x t (x::z::zs) :=
            ⟨rfl,by rw [List.getLast?_cons_cons,tr.2.1],List.isChain_cons_cons.mpr ⟨xz,rest⟩⟩
          have nd' : (x::z::zs).Nodup :=
            List.nodup_cons.mpr ⟨fun m => nx (List.mem_cons_of_mem y m),nd.tail.tail⟩
          have sub' : ∀ v ∈ K, dropSite B y v :=
            fun v hv => ⟨sub v hv,fun eq => hy (eq ▸ hv)⟩
          obtain ⟨hr,c⟩ := ih (x::z::zs).length (by simp only [List.length_cons] at len ⊢; omega)
            hs sub' shorter nd' rfl
          rw [show retain K (x::y::z::zs) = retain K (x::z::zs) by simp [retain,hs,hy]]
          refine ⟨hr,c.trans ?_⟩
          change tariff W x z + cost (tariff W) (z::zs) =
            tariff W x y + (tariff W y z + cost (tariff W) (z::zs))
          rw [← add_assoc,price]

theorem Protected.threshold (g : Protected ψ E K) {W : R} (hw : 0 ≤ W)
    {s t : Site C} (hs : s ∈ K) (ht : t ∈ K) (T : R) :
    (∃ p, route (expanded E ψ) s t p ∧ cost (shifted W) p ≤ T) ↔
    (∃ q, route (compressed E ψ K) s t q ∧ cost (tariff W) q ≤ T) := by
  constructor
  · rintro ⟨p,h,hc⟩
    have nn : ∀ u v : Site C, expanded E ψ u v → 0 ≤ shifted W u v :=
      fun u v _ => add_nonneg (energy_nn u v) hw
    obtain ⟨q,r,nd,le,_⟩ := Ordered.erase nn h
    obtain ⟨a,c⟩ := g.contract W hs ht (fun _ _ => trivial) r nd
    exact ⟨_,a,by rw [c,← cost_shifted W r.2.2]; exact le.trans hc⟩
  rintro ⟨q,h,hc⟩
  obtain ⟨p,r,_,c⟩ := (suppression E ψ K W).walk hs h
  exact ⟨p,r,c.le.trans hc⟩

end PathDiscrepancy.Grid
