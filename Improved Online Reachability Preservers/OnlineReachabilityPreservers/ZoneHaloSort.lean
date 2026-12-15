import OnlineReachabilityPreservers.ZoneHaloSplit

/-! Pack arbitrary pairs of lower ranks. Sort first and keep the more frequent orientation separately on each path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open WindowPair
variable {m q W c T : ℕ} {s : Finset (Fin n)} {a b : Fin n → ℕ}

def Mixed (s : Finset (Fin n)) (a b : Fin n → ℕ) (W m c : ℕ) :=
  ∃ q, q*W ≤ c + 2*m ∧ ∃ u ⊆ s, m ≤ 100*u.card ∧ ∃ tag : Fin n → ℕ,
    (∀ i ∈ u, tag i < q) ∧ (∀ j, (u.filter fun i => tag i = j).card ≤ W) ∧
    Separate s u tag a ∧ Separate s u tag b

theorem reorder (pack : Pack s (fun i => min (a i) (b i)) (fun i => max (a i) (b i)) W m c) :
    Mixed s a b W m c := by
  obtain ⟨q,fit,u,part,keep,tag,size,width,lo,hi⟩ := pack
  have thin : ∃ v ⊆ u, u.card ≤ 2*v.card ∧
      ((∀ i ∈ v, a i ≤ b i) ∨ (∀ i ∈ v, b i ≤ a i)) := by
    have total := card_filter_add_card_filter_not (s:=u) (fun i => a i ≤ b i)
    by_cases ok : u.card ≤ 2*(u.filter fun i => a i ≤ b i).card
    · exact ⟨_,filter_subset _ _,ok,.inl (fun _ h => (mem_filter.mp h).2)⟩
    exact ⟨u.filter (fun i => ¬ a i ≤ b i),filter_subset _ _,by omega,
      .inr (fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)⟩
  obtain ⟨v,sub,pay,ord⟩ := thin
  refine ⟨q,fit,v,sub.trans part,by omega,tag,fun _ h => size _ (sub h),
    fun j => (card_le_card (filter_subset_filter _ sub)).trans (width j),?_⟩
  rcases ord with le|le
  · constructor
    · intro i z r h g d eq low high
      exact lo (sub h) (sub g) (sub d) eq (by dsimp only; rwa [min_eq_left (le z g)])
        (by dsimp only; rwa [min_eq_left (le i h)])
    intro i z r h g d eq low high
    exact hi (sub h) (sub g) (sub d) eq (by dsimp only; rwa [max_eq_right (le z g)])
      (by dsimp only; rwa [max_eq_right (le i h)])
  constructor
  · intro i z r h g d eq low high
    exact hi (sub h) (sub g) (sub d) eq (by dsimp only; rwa [max_eq_left (le z g)])
      (by dsimp only; rwa [max_eq_left (le i h)])
  intro i z r h g d eq low high
  exact lo (sub h) (sub g) (sub d) eq (by dsimp only; rwa [min_eq_right (le z g)])
    (by dsimp only; rwa [min_eq_right (le i h)])

theorem choose_width {M : ℕ} (sets : Fin p → Finset (Fin n)) (a b : Fin p → Fin n → ℕ)
    (low : ∀ i x, a i x ≤ rank (sets i) x) (high : ∀ i x, b i x ≤ rank (sets i) x)
    (hp : 0 < p) (dense : p ≤ M) (mass : (∑ i, (sets i).card) = M)
    (ht : 0 < T) (size : ∀ i, (sets i).card/(M/p) < 2^(T*T)) :
    ∃ W ≥ M/p, ∃ m c : Fin p → ℕ, M ≤ 320*T*(∑ i, m i) ∧
    (∑ i, c i) ≤ 640*(∑ i, m i) ∧ ∀ i, Mixed (sets i) (a i) (b i) W (m i) (c i) := by
  obtain ⟨w,wide,m,c,share,room,all⟩ :=
    select_local sets (fun i x => min (a i x) (b i x)) (fun i x => max (a i x) (b i x))
      (fun i x => ⟨min_le_max,max_le (low i x) (high i x)⟩) hp dense mass ht size
  exact ⟨w,wide,m,c,share,room,fun i => reorder (all i)⟩

end OnlineReachabilityPreservers.SevenRanks
