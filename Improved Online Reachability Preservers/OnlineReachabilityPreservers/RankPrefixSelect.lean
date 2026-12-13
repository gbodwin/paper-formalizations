import OnlineReachabilityPreservers.RankPrefixEncode

/-! Select the most frequent sorted code across the vertices, then apply the
existing offset packing at its common width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankPrefix
open WindowPair Finset
open RankSchedule (pack zoom height)
variable {p q L N e h : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
open scoped Classical
variable {T n M : ℕ}

noncomputable def outcome (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ)
    (L : ℕ) (c : Code q T) := s.filter (Fits s a b L c)

theorem cover (pos : 0 < T) (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i)
    (small : s.card/L < 2^(T^(2^q))) :
    s.card ≤ ∑ c : Code q T, (outcome s a b L c).card := by
  have sub : s ⊆ univ.biUnion (outcome s a b L (T:=T)) := by
    intro x hx
    obtain ⟨c,yes⟩ := encode pos order top small x
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨hx,yes⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

/-- A code contributes no overhead at vertices with no selected labels. -/
theorem assign (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i)
    (pos : 0 < L) (c : Code q T) :
    let W := L*2^scale c
    ∃ n, n*W ≤ 3*s.card + L ∧ ∃ v ⊆ s, (outcome s a b L c).card ≤ 5^(q+1)*v.card ∧
      ∃ tag : Fin p → ℕ, (∀ i ∈ v, tag i < n) ∧
        (∀ j, (v.filter fun i => tag i = j).card ≤ W) ∧
        Separate s v tag b ∧ ∀ j, Separate s v tag (a j) := by
  intro W
  let u := outcome s a b L c
  by_cases live : u.Nonempty
  · obtain ⟨x,hx⟩ := live
    have all (i) (hi : i ∈ u) := (mem_filter.mp hi).2
    have narrow := (all x hx).1
    have room : W ≤ s.card + L := by
      by_cases zero : s.card / L = 0
      · have eq : scale c = 0 := by simpa [height,zero] using narrow
        simp [W,eq]
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) narrow).trans
        (Nat.pow_log_le_self 2 zero)
      exact (show W ≤ s.card from by
        unfold W
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le pos).mp le).trans (Nat.le_add_right ..)
    let g (j) := zoom (height s L) (scale c) (atRank c j)
    let k (j) := (atRank c j).2.val
    obtain ⟨m,pay,rest⟩ := pack (u:=u) (filter_subset ..) order top (by unfold W; positivity : 0 < W)
      g k (fun j i hi => ((all i hi).2 j).1) (fun j => ((all x hx).2 j).2)
    exact ⟨m,by omega,rest⟩
  have eq := not_nonempty_iff_eq_empty.mp live
  refine ⟨0,by simp,∅,empty_subset _,?_,fun _ => 0,?_⟩
  · change u.card ≤ _
    simp [eq]
  simp [Separate]

theorem select (sets : Fin n → Finset (Fin p)) (A : Fin n → Fin q → Fin p → ℕ)
    (B : Fin n → Fin p → ℕ) (order : ∀ v j, Ordered (sets v) (A v j) (B v))
    (top : ∀ v i, B v i ≤ rank (sets v) i)
    (hn : 0 < n) (dense : n ≤ M) (mass : (∑ v, (sets v).card) = M)
    (pos : 0 < T) (small : ∀ v, (sets v).card/(M/n) < 2^(T^(2^q))) :
    ∃ W ≥ M/n, ∃ (size : Fin n → ℕ) (u : Fin n → Finset (Fin p)) (tag : Fin n → Fin p → ℕ),
      (∑ v, size v)*W ≤ 4*M ∧ M ≤ budget q T * 5^(q+1) * ∑ v, (u v).card ∧
      (∀ v, u v ⊆ sets v) ∧ (∀ v, ∀ i ∈ u v, tag v i < size v) ∧
      (∀ v j, ((u v).filter fun i => tag v i = j).card ≤ W) ∧
      (∀ v, Separate (sets v) (u v) (tag v) (B v)) ∧
      (∀ v j, Separate (sets v) (u v) (tag v) (A v j)) := by
  let U (v : Fin n) (c : Code q T) := outcome (sets v) (A v) (B v) (M/n) c
  have all := sum_le_sum (s:=univ) fun v _ => cover pos (order v) (top v) (small v)
  rw [mass,sum_comm] at all
  have ne : (univ : Finset (Code q T)).Nonempty := by
    by_contra! none
    rw [none,sum_empty] at all
    omega
  obtain ⟨c,_,best⟩ := exists_max_image univ (fun c => ∑ v, (U v c).card) ne
  let W := M/n*2^scale c
  choose size cap u sub cost tag bound fit sep each using fun v =>
    assign (order v) (top v) (Nat.div_pos dense hn) c
  refine ⟨W,Nat.le_mul_of_pos_right _ (by positivity),size,u,tag,?_,?_,sub,bound,fit,sep,each⟩
  · have room := sum_le_sum (s:=univ) fun v _ => cap v
    rw [← sum_mul,sum_add_distrib,← mul_sum,mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at room
    exact room.trans (by have := Nat.mul_div_le M n; omega)
  have upper := all.trans (sum_le_sum best)
  rw [sum_const,card_univ,smul_eq_mul] at upper
  have lower := sum_le_sum (s:=univ) fun v _ => cost v
  rw [← mul_sum] at lower
  rw [mul_assoc]
  exact upper.trans (Nat.mul_le_mul (count pos) lower)

end OnlineReachabilityPreservers.RankPrefix
