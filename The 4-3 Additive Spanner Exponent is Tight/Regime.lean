import Additive.Box
import Additive.Counts

/-! Check the precise three-coordinate tradeoff used in place of [20].
No appeal to the cited existence theorem or to rounded path splitting. -/
namespace Regime
open AdditiveLB AdditiveLB.Box Fintype
variable {d k m : ℕ}

theorem last_large (hk : 0 < k) (p : Pair d k m) :
    m^2 ≤ (atStep hk p k).2.val := by
  simp only [atStep,min_self]
  have := (rise_lo p.1).trans (Nat.le_mul_of_pos_left (rise p.1) hk)
  omega

theorem first_small (hk : 0 < k) (p : Pair d k m) :
    (atStep hk p 0).2.val < m^2 := by
  simp [atStep]

theorem identify_ends (hk : 0 < k) (p q : Pair d k m)
    (e : atStep hk p 0 = atStep hk q 0)
    (t : atStep hk p k = atStep hk q k) : p = q := by
  apply identify hk q p k k le_rfl le_rfl t
  funext j
  have x := congrArg (fun u : Point d k m ↦ (u.1 j).val) e
  have y := congrArg (fun u : Point d k m ↦ (u.1 j).val) t
  simp only [atStep,Nat.zero_min,zero_mul,add_zero,min_self] at x y
  rw [x] at y
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel y))

theorem unordered (hk : 0 < k) :
    Function.Injective (fun p : Pair d k m ↦ s(atStep hk p 0,atStep hk p k)) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨x,y⟩|⟨x,_⟩
  · exact identify_ends hk p q x y
  · have hq := last_large hk q
    rw [← x] at hq
    exact absurd hq (first_small hk p).not_ge

theorem packed_unordered (hk : 0 < k) :
    let B := build d k m hk
    Function.Injective (fun r : Pair d k m × Pair d k m ↦ s(rho B r 0,rho B r (2*k))) := by
  intro B p q h
  have en (r : Pair d k m × Pair d k m) :
      rho B r (2*k) = (false,atStep hk r.1 k,atStep hk r.2 k) := by
    simp [rho,B,build,show (2*k+1)/2=k by omega]
  have st (r : Pair d k m × Pair d k m) :
      rho B r 0 = (false,atStep hk r.1 0,atStep hk r.2 0) := rfl
  rcases Sym2.eq_iff.mp h with ⟨x,y⟩|⟨x,_⟩
  · simp only [st,en,Prod.mk.injEq,true_and] at x y
    exact Prod.ext (identify_ends hk _ _ x.1 y.1) (identify_ends hk _ _ x.2 y.2)
  · simp only [st,en,Prod.mk.injEq,true_and] at x
    have t := last_large hk q.1
    rw [← x.1] at t
    exact absurd t (first_small hk p.1).not_ge

theorem tradeoff (k m : ℕ) (hk : 0 < k) :
    let v := card (Point 2 k m)
    let p := card (Pair 2 k m)
    let E := Nat.card (raw (build 2 k m hk)).edgeSet
    v = 16*k^3*m^4 ∧ p = k^2*m^6 ∧ E = p*k ∧
    v^3 = 4096*p^2*k^5 ∧ v^3*p^3 = 4096*E^5 := by
  have x : card (Point 2 k m) = 16*k^3*m^4 := by
    simp only [Point,card_prod,card_fun,card_fin]
    ring
  have y : card (Pair 2 k m) = k^2*m^6 := by
    simp only [Pair,Dir,card_prod,card_fun,card_fin]
    ring
  dsimp only
  rw [raw_count,Nat.card_eq_fintype_card,x,y]
  exact ⟨rfl,rfl,rfl,by ring,by ring⟩
#print axioms unordered
#print axioms packed_unordered
#print axioms tradeoff
end Regime
