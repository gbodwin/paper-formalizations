import LightEFTSpanners.CorrectedPackingDensity

/-! Handshaking with edge identities. A nonempty network assigned
entirely to k forests has an incident vertex of degree below 2k. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {V E : Type*} [DecidableEq V] {k : ℕ} {G : Net V E} {D : Finset E} {p : Paint E k}

instance decAcross (G : Net V E) (e : E) (S : Finset V) : Decidable (Across G e S) :=
  inferInstanceAs (Decidable (((G e).1 ∈ S ∧ (G e).2 ∉ S) ∨
    ((G e).2 ∈ S ∧ (G e).1 ∉ S)))

def boundary (G : Net V E) (D : Finset E) (S : Finset V) := D.filter fun e => Across G e S
def incident (G : Net V E) (D : Finset E) (v : V) := boundary G D {v}

theorem boundary_sum (G : Net V E) (D : Finset E) (S : Finset V) :
    (boundary G D S).card = ∑ e ∈ D, if Across G e S then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem degree_bound (G : Net V E) (D : Finset E) (X : Finset V) :
    ∑ v ∈ X, (incident G D v).card ≤ 2*D.card := by
  simp only [incident,boundary_sum]
  rw [sum_comm]
  have hh : 2*D.card = ∑ _e ∈ D, (2:ℕ) := by simp [mul_comm]
  rw [hh]
  apply sum_le_sum
  intro e _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have h : (X.filter fun v => Across G e {v}) ⊆ {(G e).1,(G e).2} := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h | h
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp h.1).symm)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (mem_singleton.mp h.1).symm))
  exact (card_le_card h).trans (by
    by_cases he : (G e).1 = (G e).2
    · simp [he]
    · simp [he])

variable [DecidableEq E]

omit [DecidableEq V] in
theorem Sound.no_loop (h : Sound G D p) (ht : ∀ e ∈ D, ∃ i, e ∈ p.tree i)
    (e : E) (he : e ∈ D) : (G e).1 ≠ (G e).2 := by
  obtain ⟨i,hi⟩ := ht e he
  intro heq
  apply h.forest i e hi
  intro S hs
  simp [Across,Cross,heq] at hs

theorem low_degree (h : Sound G D p) (ht : ∀ e ∈ D, ∃ i, e ∈ p.tree i)
    (hd : D.Nonempty) (hk : 0 < k) :
    ∃ v, 0 < (incident G D v).card ∧ (incident G D v).card < 2*k := by
  have hh : ∃ v ∈ ground G D, (incident G D v).card < 2*k := by
    by_contra! hn
    have hb : ∑ _v ∈ ground G D, 2*k ≤ 2*D.card :=
      (sum_le_sum hn).trans (degree_bound G D _)
    rw [sum_const,smul_eq_mul,mul_comm, mul_assoc] at hb
    have hlt := total_sparse h ht hd hk
    omega
  obtain ⟨v,hv,hl⟩ := hh
  refine ⟨v,card_pos.mpr ?_,hl⟩
  rcases mem_union.mp hv with hm | hm
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    exact ⟨e,mem_filter.mpr ⟨he,Or.inl ⟨mem_singleton_self _,fun h' =>
      h.no_loop ht e he (mem_singleton.mp h').symm⟩⟩⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    exact ⟨e,mem_filter.mpr ⟨he,Or.inr ⟨mem_singleton_self _,fun h' =>
      h.no_loop ht e he (mem_singleton.mp h')⟩⟩⟩

theorem block_or_low {can : Test E} {es : List E}
    (hc : Tests G can) (hes : ∀ e ∈ D, e ∈ es) (hd : D.Nonempty) (hk : 0 < k) :
    let z := paint D es can k
    let B := block D z
    (B.Nonempty ∧ B ⊆ D ∧ Common G B (inside z B)) ∨
      ∃ v, 0 < (incident G D v).card ∧ (incident G D v).card < 2*k := by
  obtain ⟨hs,hf⟩ := paint_spec hc hes k
  rcases hf.dichotomy with h | h
  · exact Or.inl ⟨h,filter_subset _ _,block_common hs⟩
  · exact Or.inr (low_degree hs h hd hk)

end LightEFTSpanners.Pack
