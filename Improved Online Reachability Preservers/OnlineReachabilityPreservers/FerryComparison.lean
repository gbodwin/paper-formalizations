import OnlineReachabilityPreservers.FerryCapacity
import OnlineReachabilityPreservers.StraitExample

/-! A smaller class of exact maxima suffices for the printed half versus full comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {k C : ℕ}

def Test (k C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, LiteralHalf k rows →
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) →
      Short rows → StrongRoutes rows → mass rows ≤ C*B

theorem of_short (test : ShortTest k C) : Test k C := by
  intro n p B hn hp full rows lit top short _
  exact test hn hp full rows lit top short

theorem Test.ratio (three : 3 ≤ k) (test : Test k C) :
    Ratio k (10*(C+3)) := by
  by_contra no
  obtain ⟨n,p,B,hn,hp,rows,ss,legal,top,h⟩ := minimizing no
  have high : (C+3)*(n+p) < mass rows :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.high
  have long := (h.drop.expansion ss legal high).length ss
  have inj := nontrivial_halfFree_paths_injective ss (fun i => by have := long i; omega)
    (by omega : 2 ≤ k) legal
  have lit : LiteralHalf k rows :=
    ⟨inj,fun i => ⟨List.length_pos_iff.mp (by have := long i; omega),ss i⟩,legal⟩
  have low := test hn hp h.full rows lit top ((h.cut ss legal).short ss)
    (routes h ss legal (by omega))
  exact h.high.not_ge (low.trans (Nat.mul_le_mul (by omega) (by omega)))

theorem Test.printed (three : 3 ≤ k) (test : Test k C) :
    Printed k ((10*(C+3)+1)*(18*fullFixedCutoffLoss k)) :=
  (test.ratio three).printed (by omega)

theorem printed_iff (three : 3 ≤ k) :
    (∃ C, Printed k C) ↔ ∃ C, Test k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,of_short (short_of_printed h)⟩,fun ⟨_,h⟩ => ⟨_,h.printed three⟩⟩

theorem weaker {n p : ℕ} {rows : Family n p} (h : StrongRoutes rows) :
    ManyRoutes rows := by
  intro S sl T tr sep l j r cap
  apply h S sl T tr sep l j r
  refine le_trans (Nat.mul_le_mul_left _ ?_) cap
  unfold routeBudget
  have := Nat.mul_le_mul_right (16*divisor (mass rows))
    (Nat.mul_le_mul_left 20 (Nat.succ_pos (2*divisor (mass rows))))
  linarith

open OnlineReachabilityPreservers.Comparison.Separator.Star

theorem old_star (p : ℕ) (hp : 0 < p) (low : p < routeBudget (p*2)) :
    ManyRoutes (rows p) := by
  intro S sl T tr sep l j r cap
  rw [Star.size] at cap l j
  have zero : r = 0 := by
    by_contra! bad
    have := (Nat.mul_le_mul_right (routeBudget (p*2)) (Nat.one_le_iff_ne_zero.mpr bad)).trans cap
    omega
  subst r
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < T.card by omega)
  have center (i : Fin p) : (i,0) ∈ pieceIncidences (rows p) univ :=
    mem_pieceIncidences.mpr ⟨mem_univ _,by simp [rows]⟩
  have len : 3 ≤ 16*divisor (mass (rows p)) := by
    have : 0 < divisor (mass (rows p)) := by unfold divisor;positivity
    omega
  have a := Route.path (sl m) (center x.1) rfl
  have c := Route.vert (center x.1) (center y.1) rfl
  have d := Route.path (center y.1) (tr b) rfl
  have use := (a.join c).join d
  refine ⟨{(∅ ∪ {0} ∪ ∅,{x.1} ∪ ∅ ∪ {y.1})},⟨?_,?_⟩,card_singleton _⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨x,m,y,b,3,len,use⟩
  · intro i hi j hj ne
    exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

/- The two groups of spokes are the ones used in Star.few. -/
theorem new_star (m : ℕ) (sizeBound : 320*divisor ((m+m)*2) ≤ m+m) :
    ¬ StrongRoutes (rows (m+m)) := by
  let p := m+m
  let L := fun i : Fin m => (i.castAdd m,(0 : Fin (p+1)))
  let R := fun i : Fin m => (Fin.natAdd m i,(0 : Fin (p+1)))
  let S := univ.image L
  let T := univ.image R
  have different : ∀ x ∈ S, ∀ y ∈ T, x.1 ≠ y.1 := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    intro eq
    have bad := congrArg Fin.val eq
    simp [L,R] at bad
    omega
  have apart : Disjoint S T := disjoint_left.mpr fun x hx hy => different x hx x hy rfl
  have center (i : Fin p) : (i,0) ∈ pieceIncidences (rows p) univ :=
    mem_pieceIncidences.mpr ⟨mem_univ _,by simp [rows]⟩
  have sl : S ⊆ pieceIncidences (rows p) univ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact center _
  have tr : T ⊆ pieceIncidences (rows p) univ := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact center _
  have sc : S.card = m := by
    rw [show S = univ.image L from rfl,card_image_of_injective _ (by
      intro i j eq; simpa [L] using eq : Function.Injective L)]
    simp
  have tc : T.card = m := by
    rw [show T = univ.image R from rfl,card_image_of_injective _ (by
      intro i j eq; simpa [R] using eq : Function.Injective R)]
    simp
  intro many
  obtain ⟨F,routes,sz⟩ := many S sl T tr apart (by rw [Star.size,sc]; omega)
    (by rw [Star.size,tc]; omega) 1 (by rw [Star.size,one_mul]; omega)
  have le := one_hub different routes
  omega

/-- Strictness on admissible families, without a maximality assertion. -/
theorem separation (k : ℕ) :
    ∃ n p, ∃ A : Family n p, LiteralHalf k A ∧ Short A ∧ ManyRoutes A ∧ ¬ StrongRoutes A := by
  let m := 2^17
  have pos : 0 < m+m := by unfold m;positivity
  have eq : divisor ((m+m)*2) = 420 := by
    rw [show (m+m)*2 = 2^19 by norm_num [m]]
    unfold divisor
    rw [Nat.log_pow (by decide : 1 < 2)]
  exact ⟨_,_,rows (m+m),literal _ _,short pos,old_star _ pos (by
    unfold routeBudget;rw [eq];norm_num [m]),new_star _ (by rw [eq];norm_num [m])⟩

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
