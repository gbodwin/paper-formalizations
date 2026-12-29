import PartialEFT.Sampling

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {k f q : ℕ} {s t : V} {p : List E}

theorem Good.simple (h : G.Good H B s t p) (strong : G.Strong H B (2*k))
    (len : p.length ≤ k) : G.Simple s t p := by
  rintro a b c x rfl _ w _
  by_contra ne
  obtain ⟨e,m⟩ := peak_exists ne
  have sub : ∀ d ∈ b, d ∈ a ++ b ++ c := fun d hd => by simp [hd]
  have nodup := (List.nodup_append.mp (List.nodup_append.mp h.trail).1).2.1
  obtain ⟨i,j,rfl⟩ := List.mem_iff_append.mp m.1
  obtain ⟨u,v,l,z,r⟩ := w.pivot
  have bound : (j ++ i).length < 2*k := by
    simp only [List.length_append,List.length_cons] at len ⊢
    omega
  have prop : ∀ d ∈ j ++ i, d ∈ H ∧ d < e := by
    intro d hd
    simp only [List.mem_append] at hd
    exact ⟨h.edges d (sub d (by simp; tauto)), m.parts nodup d (by simp; tauto)⟩
  obtain ⟨d,hd,pair⟩ := strong.detour (h.edges _ (sub e m.1)) z.symm (r.append l) bound prop
  simp only [List.mem_append] at hd
  exact h.free _ (sub e m.1) d (sub d (by simp; tauto)) pair

theorem sampling_arithmetic {m n b c x : ℕ} (hq : 0 < q) (a : 2*f ≤ q)
    (d : 4*n*q ≤ m) (block : b ≤ m*f)
    (h : m*q*x ≤ n*q^2*x + c*q^2 + b*x) : n*x ≤ c := by
  have i : 4*(n*q^2*x) ≤ m*q*x := by
    convert Nat.mul_le_mul_right x (Nat.mul_le_mul_right q d) using 1
    ring
  have j : 2*(b*x) ≤ m*q*x := by
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right x block))
    convert Nat.mul_le_mul_right x (Nat.mul_le_mul_left m a) using 1
    ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 2)
  rw [mul_right_comm]
  omega

variable [Fintype V] [Fintype E]

/-- Lemma 4.4 in a finite, floor-free form. Choose q = floor(m/(4kn)).
It suffices to retain color zero in a uniform q-coloring. -/
theorem lemma44 (hn : 0 < Fintype.card V) (hk : 0 < k)
    (strong : G.Strong H B (2*k)) (block : B.card ≤ H.card*f)
    (hq : 0 < q) (a : 2*f ≤ q) (d : 4*(k*Fintype.card V)*q ≤ H.card)
    (C : Finset (List E)) (cover : ∀ p, (∃ s t, G.Paths H B s t k p ∧ G.Simple s t p) → p ∈ C) :
    k * Fintype.card V * q^k ≤ C.card := by
  classical
  let S := C.filter (fun p => p.toFinset.card = k)
  have sub : ∀ p, (∃ s t, G.Paths H B s t k p) → p ∈ S := by
    rintro p ⟨s,t,h,l⟩
    exact mem_filter.mpr ⟨cover p ⟨s,t,⟨h,l⟩,h.simple strong l.le⟩,
      (List.toFinset_card_of_nodup h.trail).trans l⟩
  have m := G.expectation H B hn hk (fun z hz => (strong.1 z hz).2.2.ne.symm)
    S sub (fun _ h => (mem_filter.mp h).2) hq
  exact (sampling_arithmetic hq a d block m).trans (card_filter_le _ _)

theorem combine (hn : 0 < Fintype.card V) (hk : 0 < k)
    (strong : G.Strong H B (2*k)) (block : B.card ≤ H.card*f) (loc : Local H B f)
    (hq : 0 < q) (a : 2*f ≤ q) (d : 4*(k*Fintype.card V)*q ≤ H.card) :
    q^k ≤ Fintype.card V * P k f ^ (k/2) := by
  obtain ⟨C,b,c⟩ := global strong loc
  have h := (lemma44 hn hk strong block hq a d C (by
    rintro p ⟨s,t,l,_⟩; exact c p ⟨s,t,l⟩)).trans b
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ k * Fintype.card V * q^k := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ hk)
    _ ≤ _ := h
    _ = _ := by ring

end PartialEFT.Graph
