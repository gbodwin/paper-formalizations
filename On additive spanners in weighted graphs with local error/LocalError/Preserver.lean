import LocalError.Scaling
import LocalError.LightTheorems

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {T : Finset (Sym2 V)}

theorem Connected.cross (ht : N.Connected T) (S : Set V) {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, s(a,b) ∈ T := by
  obtain ⟨p,hp⟩ := ht x y
  clear ht
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ adj p ih =>
    by_cases h : b ∈ S
    · exact ih h hy (fun e he => hp e (by simp [he]))
    exact ⟨a,hx,b,h,hp _ (by simp)⟩

variable [Fintype V]

theorem Connected.card_lower (ht : N.Connected T) : Fintype.card V ≤ T.card + 1 := by
  classical
  suffices aux : ∀ (U : Finset (Sym2 V)) (S : Finset V),
      (∀ A : Finset V, S ⊆ A → A.card < Fintype.card V →
        ∃ a ∈ A, ∃ b ∉ A, s(a,b) ∈ U) → Fintype.card V ≤ U.card + S.card by
    by_cases h : 0 < Fintype.card V
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
      rw [← card_singleton x]
      apply aux T {x}
      intro A ha hl
      obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card (show A.card < (univ : Finset V).card by simpa)
      exact ht.cross (A : Set V) (ha (mem_singleton_self x)) hy
    omega
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro S hc
    by_cases h : S.card < Fintype.card V
    · obtain ⟨a,ha,b,hb,he⟩ := hc S Subset.rfl h
      have recu := ih (U.erase s(a,b)) (erase_ssubset he) (insert b S) (by
        intro A hA hl
        obtain ⟨c,hc',d,hd,hcd⟩ := hc A ((subset_insert _ _).trans hA) hl
        refine ⟨c,hc',d,hd,mem_erase.mpr ⟨?_,hcd⟩⟩
        intro eq
        rcases Sym2.eq_iff.mp eq with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact hd (hA (mem_insert_self _ _))
        · exact hd (hA (mem_insert_of_mem ha)))
      rw [card_insert_of_notMem hb] at recu
      have := card_erase_add_one he
      omega
    omega

/-- v2 L216–219. Truncation at the minimum connected weight keeps every shortest walk. -/
theorem exactPreserver [DecidableEq V] (h : ∀ x y, Nonempty (N.G.Walk x y)) :
    ∃ H, N.Spans univ H 0 ∧
      (∀ {x y} (p : N.G.Walk x y), N.Short p → Uses H p) ∧
      ∀ K, N.Valid K → N.Connected K →
        N.weight H ≤ ((Fintype.card V).choose 2 : ℝ) * N.weight K := by
  classical
  obtain ⟨T,hT,ht,hm⟩ := minimum h
  let H := N.G.edgeFinset.filter (fun e => N.w e ≤ N.weight T)
  have hv : N.Valid H := fun _ he => mem_edgeFinset.mp (mem_filter.mp he).1
  have hu {x y} (p : N.G.Walk x y) (hp : N.Short p) : Uses H p := by
    intro e he
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet he),
      ((peak_bound p).2 e he).trans ((peak_le p).trans (ht.bound p hp))⟩
  refine ⟨H,⟨hv,fun _ _ p hp => ⟨p, hu p hp, by simp⟩⟩,@hu,?_⟩
  intro K hk hc
  have hh : H.card ≤ (Fintype.card V).choose 2 :=
    (card_le_card (filter_subset _ _)).trans N.G.card_edgeFinset_le_card_choose_two
  have h1 := sum_le_card_nsmul H N.w (N.weight T) fun _ he => (mem_filter.mp he).2
  rw [nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul (by exact_mod_cast hh) (hm K hk hc) (N.weight_nn T) (by positivity))

end LocalError.Network
