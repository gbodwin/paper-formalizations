import Spanning.SolidCount
import Spanning.SolidReach

/-! PDF pp. 13–14. A distributional repair on the explicit port model.
A single event includes both correctness of the *whole* output and
density of its restriction to all unvisited blocks taken together. -/
namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k u l : ℕ} {V : Type} [Fintype V]
    (D : Blocks n b V s h) (X : Board b V s) (P : Scheme n p q)

def portKey (z : Tests b V s) : Vertex n × Vertex n :=
  let e := D.edge z.1 z.2 (reply z.2 (X z.1))
  key e.1 e.2

noncomputable def unseenEdges (i : P.Seed) : Graph (Vertex n) :=
  (univ.filter fun z : Tests b V s =>
    D.readout X P i z = true ∧ z.1 ∉ D.seen X (P.program i)).image (D.portKey X)

noncomputable def denseWins (k : ℕ) :=
  (wins P (D.input X) k false).filter fun i =>
    Fintype.card (Tests b V s) ≤ 48*(D.unseenEdges X P i).card

theorem dense_sound {i : P.Seed} (m : i ∈ D.denseWins X P k) :
    ∃ H, Spans (D.input X).graph H ∧ H.card ≤ k ∧ D.unseenEdges X P i ⊆ H ∧
      Fintype.card (Tests b V s) ≤ 48*(D.unseenEdges X P i).card ∧
      ∀ e ∈ D.unseenEdges X P i, ∃ z : Tests b V s,
        z.1 ∉ D.seen X (P.program i) ∧ D.portKey X z = e := by
  classical
  obtain ⟨w,t⟩ := mem_filter.mp m
  obtain ⟨_,H,sp,sz,ans⟩ := mem_filter.mp w
  refine ⟨H,sp,sz,?_,t,?_⟩
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (ans _ _ (by simp)).mp (mem_filter.mp hz).2.1
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact ⟨z,(mem_filter.mp hz).2.2,rfl⟩

theorem partition_calls (i : P.Seed) :
    yes univ (D.readout X P i) ≤ 2*(D.unseenEdges X P i).card +
      p*Fintype.card (PortPair V s) := by
  classical
  let U := D.unseenEdges X P i
  let T := D.seen X (P.program i)
  have sub : (univ.filter fun z => D.readout X P i z = true) ⊆
      (univ.filter fun z => D.portKey X z ∈ U) ∪ T ×ˢ (univ : Finset (PortPair V s)) := by
    intro z hz
    by_cases a : z.1 ∈ T
    · exact mem_union_right _ (mem_product.mpr ⟨a,mem_univ _⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,a⟩)⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  refine Nat.add_le_add (D.sparse X U) ?_
  rw [card_product,card_univ]
  exact Nat.mul_le_mul_right _ (D.few X _)

theorem joint_budget (ok : 2*P.coins.card ≤ 3*(wins P (D.input X) k false).card) :
    let m := Fintype.card (PortPair V s)
    let T := Fintype.card (Tests b V s)
    144*(∑ z : Tests b V s, D.actual X z.1 P z.2) ≤
      144*P.coins.card*(p*m)+54*P.coins.card*T+144*(D.denseWins X P k).card*T := by
  classical
  intro m T
  let W := wins P (D.input X) k false
  let R := D.denseWins X P k
  have missing : 3*(P.coins \ W).card ≤ P.coins.card := by
    have a : W ⊆ P.coins := filter_subset _ _
    rw [card_sdiff_of_subset a]
    change 2*P.coins.card ≤ 3*W.card at ok
    omega
  have sub : R ⊆ P.coins := (filter_subset _ W).trans (filter_subset _ _)
  have each (i : P.Seed) (hi : i ∈ P.coins) :
      48*yes univ (D.readout X P i) ≤ 48*(p*m)+2*T+
        (if i ∈ P.coins \ W then 48*T else 0)+(if i ∈ R then 48*T else 0) := by
    have cap : yes univ (D.readout X P i) ≤ T := card_le_univ _
    by_cases hw : i ∈ W
    · by_cases hr : i ∈ R
      · rw [ite_eq_left hr]
        omega
      have l : ¬ T ≤ 48*(D.unseenEdges X P i).card :=
        fun e => hr (mem_filter.mpr ⟨hw,e⟩)
      have g := D.partition_calls X P i
      change _ ≤ _ + p*m at g
      omega
    · rw [ite_eq_left (show i ∈ P.coins \ W from mem_sdiff.mpr ⟨hi,hw⟩)]
      omega
  have g := sum_le_sum (s := P.coins) each
  rw [← mul_sum,transpose_yes,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset,
    inter_eq_right.mpr sub] at g
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at g
  change 144*(∑ z : Tests b V s, yes P.coins (fun i => D.readout X P i z)) ≤
    144*P.coins.card*(p*m)+54*P.coins.card*T+144*R.card*T
  linarith only [g,Nat.mul_le_mul_right T missing]

/-- At least one twelfth of the product mass is simultaneously correct
and dense on untouched blocks. No assumption of independent outputs. -/
theorem joint_density (U : Finset (Board b V s)) (few : 48*p ≤ b)
    (pos : 0 < Fintype.card (Tests b V s))
    (ok : ∀ Y ∈ U, 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card)
    (port : ∀ j a, U.card*P.coins.card ≤
      2*(∑ Y ∈ U, D.actual Y j P a) + 2*(∑ Y ∈ U, (D.losses Y j P).card)) :
    U.card*P.coins.card ≤ 12*(∑ Y ∈ U, (D.denseWins Y P k).card) := by
  let Z := Tests b V s
  let m := Fintype.card (PortPair V s)
  have t : Fintype.card Z = b*m := by
    change Fintype.card (Fin b × PortPair V s) = _
    rw [Fintype.card_prod,Fintype.card_fin]
  have a := sum_le_sum (s := (univ : Finset Z)) (fun z _ => port z.1 z.2)
  have r := sum_le_sum (s := U) (fun Y hY => D.joint_budget Y P (ok Y hY))
  have f := sum_le_sum (s := U) (fun Y _ => D.total_loss P Y)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,t,sum_add_distrib,← mul_sum,
      ← mul_sum,sum_comm (s := univ) (t := U),sum_comm (s := univ) (t := U)] at a
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← sum_mul,← mul_sum] at r
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at f
  have e : Fintype.card (Tests b V s) = b*Fintype.card (PortPair V s) := t
  rw [e] at r
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [e]
  unfold m Z at a
  linarith only [a,r,f,Nat.mul_le_mul_right
    (U.card*P.coins.card*Fintype.card (PortPair V s)) few]

variable [DecidableEq V]

theorem ordinary_density (sz : Fintype.card V = 2*h) (hp : 4 ≤ h)
    (odd : h*(s*s) = 2*u+1) (live : (pool V s).Nonempty)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h)
    (few : 48*p ≤ b) (pos : 0 < Fintype.card (Tests b V s))
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I k false).card) :
    let U := boards (pool V s) b
    U.card*P.coins.card ≤ 12*(∑ Y ∈ U, (D.denseWins Y P k).card) :=
  D.joint_density P _ few pos (fun Y _ => ok (D.input Y))
    (fun j a => D.per_port P j a sz hp odd live size ok)

theorem supported_density (sz : Fintype.card V = 2*h) (hp : 5 ≤ h)
    (odd : h = 2*l+1) (sq : s*s = 2*u+1) (up : 0 < u) (live : (Connected.ordinary V s).Nonempty)
    (size : 2*(24*(q*(s*s))+1)*(2*(q*(s*s))+3)+2*(2*(q*(s*s))+3) ≤ h)
    (few : 48*p ≤ b) (pos : 0 < Fintype.card (Tests b V s))
    (ok : ∀ Y, AllSolid Y → 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card) :
    let U := boards (Connected.ordinary V s) b
    U.card*P.coins.card ≤ 12*(∑ Y ∈ U, (D.denseWins Y P k).card) :=
  D.joint_density P _ few pos (fun Y hY => ok Y (supported Y hY))
    (fun j a => D.solid_per_port P j a sz hp odd sq up live size ok)

end Spanning.Lower.Exposure.Blocks
