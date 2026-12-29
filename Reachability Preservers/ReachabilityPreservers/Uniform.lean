import ReachabilityPreservers.Lottery
import ReachabilityPreservers.Algorithms

namespace ReachabilityPreservers.Uniform
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G P : Graph V} {S : Finset V}

theorem chance_bound {rank : V → ℕ} {b : ℕ} (dag : Ranked G rank)
    (width : ∀ v, rank v < 2^b) (src : ∀ p ∈ P, p.1 ∈ S)
    (c : ℕ) (hn : 0 < Fintype.card V) :
    let k := (c+2)*bits (Fintype.card V)
    let Y := law P S rank b k G.card G
    0 < Y.card ∧ Fintype.card V ^ c * rare Y ≤ Y.card := by
  let k := (c+2)*bits (Fintype.card V)
  let Y := law P S rank b k G.card G
  have eq : Y.card = mass k G.card := law_card _ _ _ _ _ _ _ rfl
  change 0 < Y.card ∧ _ ≤ Y.card
  rw [eq]
  refine ⟨mass_pos _ _,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card V^2 from Nat.pow_pos hn)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ (high_probability _ c)).trans
  apply (chance dag width src k _ rfl).trans
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_prod,sq] using card_le_univ G

theorem any_lift {r : V → V} {B H : Graph V} (c : Representatives G r)
    (h : Preserves (dag G r) B (rename r P)) (exp : Expansion G r B H) :
    Preserves G H P ∧ H.card ≤ 2*Fintype.card V + B.card := by
  obtain ⟨K,E,rfl,sub,k,l,es,b,w⟩ := exp
  have a (v) : Reach (K ∪ E) v (r v) := liftReach subset_union_left (l _ _ (c.up _) (c.down _))
  have d (v) : Reach (K ∪ E) (r v) v := liftReach subset_union_left (l _ _ (c.down _) (c.up _))
  refine ⟨⟨union_subset sub es,fun p hp u => ?_⟩,(card_union_le _ _).trans (Nat.add_le_add k b)⟩
  have t := h.2 (r p.1,r p.2) (mem_image.mpr ⟨p,hp,rfl⟩) (compress r u)
  refine (a _).trans ((substitute t ?_).trans (d _))
  intro z hz
  obtain ⟨e,he,rfl⟩ := w z hz
  exact ((d _).tail (mem_union_right _ he)).trans (a _)

/-- No extremal function is an input to the sampling law, its stopping rule or
its cost. The extremal function occurs only in the output size guarantee. -/
theorem theorem_nine (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (hn : 2 ≤ Fintype.card V) (hp : 1 ≤ P.card) (c : ℕ) :
    ∀ r : V → V, Representatives G r →
      let D := dag G r
      let Q := rename r P
      let T := S.image r
      let n := Fintype.card V
      let b := bits n
      let k := (c+2)*b
      ∀ rank : V → ℕ, Ranked D rank → (∀ v, rank v < 2^b) →
      let Y := law Q T rank b k D.card D
      0 < Y.card ∧ n^c * rare Y ≤ Y.card ∧
      ∀ a ∈ Y, Preserves D a.graph Q ∧
        (∃ H, Expansion G r a.graph H) ∧
        (∀ H, Expansion G r a.graph H → Preserves G H P ∧ H.card ≤ 6*RP V P.card S.card ∧
          H.card ≤ 8*n + 2*Nat.sqrt (n*(P.card*S.card))) ∧
        (a.slow = false →
          a.charge ≤ (8*k+10*b+13)*G.card*S.card + 2*P.card) := by
  intro r f
  let D := dag G r
  let Q := rename r P
  let T := S.image r
  let n := Fintype.card V
  let b := bits n
  let k := (c+2)*b
  have ds : D.card ≤ G.card := (card_filter_le _ _).trans card_image_le
  have ts : T.card ≤ S.card := card_image_le
  have ps : Q.card ≤ P.card := card_image_le
  have pos : 0 < T.card := by
    obtain ⟨p,h⟩ := card_pos.mp hp
    exact card_pos.mpr ⟨_,mem_image_of_mem r (src p h)⟩
  obtain ⟨hs,cap⟩ := capacities P S src
  have z : RP V Q.card T.card ≤ RP V P.card S.card := rp_mono ps ts hs cap
  have source (p) (h : p ∈ Q) : p.1 ∈ T := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,src e he,rfl⟩
  refine fun rank d w => ?_
  obtain ⟨u,v⟩ := chance_bound d w source c (by omega)
  refine ⟨u,v,fun a h => ?_⟩
  obtain ⟨p,size,cost⟩ := sound d w source pos k D.card rfl a h
  obtain ⟨H,q,_⟩ := expand f p
  refine ⟨p,⟨H,q⟩,fun J j => ?_,fun j => ?_⟩
  obtain ⟨s,e⟩ := any_lift f p j
  have t := e.trans (Nat.add_le_add_left (size.trans (Nat.mul_le_mul_left _ z)) _)
  refine ⟨s,t.trans (rp_linear P S src hn hp),?_⟩
  · have t' := rp_one (V := V) P.card S.card
    omega
  · exact ((cost j).trans (budget_le D Q b k T)).trans
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ ds) ts) (Nat.mul_le_mul_left _ ps))

theorem rank_exists (r : V → V) (f : Representatives G r) :
    ∃ rank, Ranked (dag G r) rank ∧ ∀ v, rank v < 2^bits (Fintype.card V) := by
  refine ⟨_,dag_rank f,fun v => ?_⟩
  exact (card_le_univ (ancestors G v)).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

end ReachabilityPreservers.Uniform
