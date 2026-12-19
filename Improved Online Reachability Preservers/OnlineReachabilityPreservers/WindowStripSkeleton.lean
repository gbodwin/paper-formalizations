import OnlineReachabilityPreservers.WindowStripFlux
import OnlineReachabilityPreservers.WindowStripCount
import OnlineReachabilityPreservers.IntersectionOrder

/-! Exclusion on a strip before attaching the terminals. Only local
conditions on individual comparisons and incidence labels are needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
variable {n limit d : ℕ} {V I : Type*}

/-- The two boundary weights of a supporting row are indexed by Bool.
A main comparison earns a positive charge on paired supporting rows.
A supporting comparison spends charge on its own row. -/
structure Skeleton (n limit d : ℕ) (rel : I → V → V → Prop) where
  aux : I → Prop
  right : I → Bool
  rep : V → Label n limit d
  cut : I → Bool → Cut n limit d
  loc : I → Bool → V → ℕ
  toll : I → Bool → I → V → V → ℤ
  cost : I → I → V → V → ℤ
  split : ∀ a i x y, rel i x y →
    cost a i x y = toll a false i x y + toll a true i x y
  cross : ∀ a b i x y, rel i x y → (cut a b).Cross (loc a b) rep x y (toll a b i x y)
  off : ∀ a i x y, rel i x y → a ≠ i → 0 ≤ cost a i x y
  neg : ∀ i x y, rel i x y → aux i → cost i i x y < 0
  roles : ∀ a i x y, rel i x y → 0 < cost a i x y → aux a ∧ ¬ aux i
  same : ∀ a i j x y u v, rel i x y → rel j u v →
    0 < cost a i x y → cost a i x y = cost a j u v → i = j
  two : ∀ a r i j x y u v w z, rel r x y → rel i u v → rel j w z →
    0 < cost a i u v → 0 < cost a j w z → cost a r x y < cost a i u v + cost a j w z
  partner : ∀ a i x y, rel i x y → 0 < cost a i x y →
    ∃ b, 0 < cost b i x y ∧ right a ≠ right b ∧
      ∀ j u v, rel j u v → 0 < cost a j u v → 0 < cost b j u v → i = j
  covered : ∀ i x y, rel i x y → ¬ aux i → ∃ a, 0 < cost a i x y

namespace Skeleton
variable {rel : I → V → V → Prop} (s : Skeleton n limit d rel) {k : ℕ}

theorem total [Nontrivial (ZMod d)] (b : Bridge rel k) (short : (k+2)*6 ≤ limit) (a : I) :
    (∑ i, s.cost a (b.arc i) (b.vertex i.castSucc) (b.vertex i.succ)) =
      s.cost a b.river (b.vertex 0) (b.vertex (Fin.last _)) := by
  have eq (i : Fin (k+1)) (_ : i ∈ univ) := s.split a _ _ _ (b.arcStep i)
  rw [sum_congr rfl eq,sum_add_distrib,
    Cut.conserve b _ (s.cross a false) short,Cut.conserve b _ (s.cross a true) short,
    s.split a _ _ _ b.riverStep]

theorem free [Nontrivial (ZMod d)] (room : 36 ≤ limit) (s : Skeleton n limit d rel) :
    BridgeFree rel 6 := by
  classical
  intro k small
  refine ⟨fun b => ?_⟩
  let r := b.river
  let S := univ.image b.arc
  let chain (i : Fin (k+1)) := (b.vertex i.castSucc,b.vertex i.succ)
  let ends := Function.extend b.arc chain (fun _ => (b.vertex 0,b.vertex (Fin.last _)))
  have arc (i) : ends (b.arc i) = chain i := b.distinctArcs.extend_apply _ _ _
  have river : ends r = (b.vertex 0,b.vertex (Fin.last _)) := by
    unfold ends Function.extend
    simp only [r, dite_eq_right (show ¬ ∃ i, b.arc i = b.river from
      fun ⟨i,e⟩ => b.river_ne_arc i e.symm)]
  let cost (a i : I) := if rel i (ends i).1 (ends i).2 then
    s.cost a i (ends i).1 (ends i).2 else 0
  have main (a) : cost a r = s.cost a b.river (b.vertex 0) (b.vertex (Fin.last _)) := by
    unfold cost
    rw [river,ite_eq_left b.riverStep]
  have good (a i) (pos : 0 < cost a i) : rel i (ends i).1 (ends i).2 := by
    by_contra no
    simp [cost,no] at pos
  have pay : Balance S r cost s.aux s.right := by
    constructor
    · intro on
      obtain ⟨i,_,e⟩ := mem_image.mp on
      exact b.river_ne_arc i e.symm
    · intro a
      unfold S
      rw [sum_image b.distinctArcs.injOn,main]
      refine Eq.trans (sum_congr rfl ?_) (s.total b (by omega) a)
      intro i _
      unfold cost
      rw [arc,ite_eq_left (b.arcStep i)]
    · intro a i ne
      unfold cost
      split
      · exact s.off a i _ _ ‹_› ne
      exact le_rfl
    · intro aux
      rw [main]
      exact s.neg _ _ _ b.riverStep aux
    · intro a i hit
      have e := good _ _ hit
      exact s.roles a i _ _ e (by simpa [cost,e] using hit)
    · intro a i hit eq
      have e := good a i (by rwa [← eq])
      rw [main] at hit eq
      exact s.same a _ _ _ _ _ _ b.riverStep e hit (by simpa [cost,e] using eq)
    · intro a i j hi hj
      have ei := good a i hi
      have ej := good a j hj
      rw [main]
      simp only [cost,ite_eq_left ei,ite_eq_left ej] at hi hj ⊢
      exact s.two a _ _ _ _ _ _ _ _ _ b.riverStep ei ej hi hj
    · intro a i hit
      have e := good _ _ hit
      obtain ⟨t,h,opp,u⟩ := s.partner a i _ _ e (by simpa [cost,e] using hit)
      refine ⟨t,by simpa [cost,e] using h,opp,?_⟩
      intro j hj ht
      have ej := good _ _ hj
      exact u _ _ _ ej (by simpa [cost,ej] using hj) (by simpa [cost,ej] using ht)
    · intro notAux
      obtain ⟨a,h⟩ := s.covered _ _ _ b.riverStep notAux
      exact ⟨a,by rw [main];exact h⟩
  have := Balance.bridge b pay
  omega

end Skeleton
end OnlineReachabilityPreservers.WindowStrip
