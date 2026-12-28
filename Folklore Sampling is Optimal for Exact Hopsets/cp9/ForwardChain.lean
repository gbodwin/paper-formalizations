import ChainLoad
import Repair
namespace BH.Chains
open Finset

variable {V : Type} {G : Graph V} {h : V → ℕ}

def orient (G : Graph V) (h : V → ℕ) : Graph V := fun x y c =>
  G x y c ∧ h y = h x+1

theorem forward {x y c m} (p : Walk G x y c m)
    (adj : ∀ u v w, G u v w → h v = h u+1 ∨ h u = h v+1) :
    h y ≤ h x+m ∧ (h y = h x+m → Walk (orient G h) x y c m) := by
  induction p with
  | nil => exact ⟨le_rfl,fun _ => .nil _⟩
  | @cons u v t c w i e _ ih =>
    have hh := adj _ _ _ e
    exact ⟨by omega,fun _ => .cons ⟨e,by omega⟩ (ih.2 (by omega))⟩

theorem forget {x y c m} (p : Walk (orient G h) x y c m) : Walk G x y c m := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.1 ih

theorem direct {L} {p : ℕ → V} (hp : UniqueWeighted G L p)
    (level : ∀ i ≤ L, h (p i) = i)
    (adj : ∀ u v w, G u v w → h v = h u+1 ∨ h u = h v+1) :
    UniqueWeighted (orient G h) L p := by
  obtain ⟨edge,c,⟨⟨m,w⟩,min⟩,unique⟩ := hp
  refine ⟨?_,c,⟨⟨m,(forward w adj).2 ?_⟩,fun a l q => min a l (forget q)⟩,
    fun u i j b d s r e => unique u i j b d (forget s) (forget r) e⟩
  · intro i hi
    obtain ⟨z,e⟩ := edge i hi
    exact ⟨z,e,by rw [level i hi.le,level (i+1) hi]⟩
  · have := (unique _ _ _ _ _ w (.nil _) (by simp)).1
    rw [level _ le_rfl,level _ (Nat.zero_le _)]
    omega

/-- n is the size including isolated padding. The witness records the
active graph with its exact cardinality, and the number of isolates. -/
def Expanded (n p L b : ℕ) :=
  ∃ (V J : Type) (_ : Fintype V) (G : Graph V) (h : V → ℕ)
      (I : Finset J) (P : J → ℕ → V) (pad : ℕ),
    Fintype.card V + pad = n ∧
    (∀ u v c, G u v c → h v = h u+1 ∧ 0 ≤ c) ∧
    (∀ v, h v < L) ∧ I.card = p ∧
    (∀ j ∈ I, (∀ i < L, h (P j i) = i) ∧ UniqueWeighted G (L-1) (P j)) ∧
    Set.InjOn (fun j => (P j 0,P j (L-1))) I ∧
    (∀ x s, s < L → ∀ T ⊆ I, (∀ j ∈ T, P j s = x) → T.card ≤ b) ∧
    ∀ x y s z, 0 < z → s+z < L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = x ∧ P j (s+z) = y) → T.card*z ≤ L

theorem make {n n₁ p L b : ℕ} (w : WeightedFamily n₁ p L b)
    (K : ℕ) (fit : (K+1)*n₁ ≤ n) (small : b ≤ L+1) :
    Expanded n p ((K+1)*(L+1)) b := by
  obtain ⟨V,J,inst,G,h,I,P,card,und,bound,adj,cnt,good,inj,pair,vertex⟩ := w
  have prof : Profile I P (L+1) b :=
    ⟨fun x s hs => vertex x s (Nat.le_of_lt_succ hs),
      fun x y s d hd hsd T sub _ => pair x y s d hd (Nat.le_of_lt_succ hsd) T sub⟩
  have load := expanded_load K prof small
  let H := fun u : V × Fin (K+1) => (K+1)*h u.1+u.2.val
  have endEq : (K+1)*(L+1)-1 = (K+1)*L+K := by rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨V × Fin (K+1),J,inferInstance,chain (orient G h) K,H,I,
    fun j => extend K (P j),n-(K+1)*n₁,?_,?_,?_,cnt,?_,?_,load⟩
  · rw [Fintype.card_prod,Fintype.card_fin,card,Nat.mul_comm n₁,Nat.add_sub_of_le fit]
  · intro u v c e
    unfold H
    rcases e with ⟨h₁,h₂,rfl⟩|⟨h₁,h₂,e,hh⟩
    · rw [h₁,h₂]
      exact ⟨by omega,le_rfl⟩
    · rw [hh,Nat.mul_add,Nat.mul_one,h₁,h₂]
      exact ⟨by omega,(und _ _ _ e).2.1.le⟩
  · intro u
    unfold H
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_left (K+1) (bound u.1)
    omega
  · intro j hj
    obtain ⟨level,path⟩ := good j hj
    rw [endEq]
    refine ⟨?_,unique K (direct path level adj)⟩
    intro i hi
    have lo : i/(K+1) < L+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mpr
      (by rw [Nat.mul_comm]; exact hi)
    change (K+1)*h (P j (i/(K+1)))+i%(K+1) = i
    rw [level _ (Nat.le_of_lt_succ lo),Nat.div_add_mod]
  · intro i hi j hj eq
    obtain ⟨a,d⟩ := Prod.mk.inj eq
    have e (j : J) : extend K (P j) ((K+1)*(L+1)-1) = last K (P j L) := by
      rw [endEq]
      exact at_pos K (P j) L (Fin.last K)
    dsimp only at d
    rw [e,e] at d
    apply inj hi hj
    exact Prod.ext (by simpa [extend] using congrArg Prod.fst a) (congrArg Prod.fst d)

end BH.Chains
#print axioms BH.Chains.make
