import Amplification
open SimpleGraph Finset
open scoped Classical
namespace Review
variable {V : Type} [Fintype V]

/-- Read the theorem without using the library's Spans or Conclusion as the result. -/
theorem explicit_main (G : SimpleGraph V) (P : Finset (V × V))
    (C k : ℕ) (hk : 0 < k)
    (hard : ∀ M : SimpleGraph V, M ≤ G →
      (∀ p ∈ P, M.edist p.1 p.2 ≤ G.edist p.1 p.2) → G.edgeFinset.card ≤ C * M.edgeFinset.card) :
    let t := (P.image Prod.fst ∪ P.image Prod.snd).card
    let n := Fintype.card V
    ∃ (W : Type) (_inst : Fintype W) (F : SimpleGraph W) (Q : Finset (W × W)),
      n*t^(k-1) ≤ Fintype.card W ∧
      Fintype.card W ≤ 10*(k+k*k)*10^k*(n*t^(k-1)) ∧
      P.card*t^(k-1) ≤ Q.card ∧ Q.card ≤ 7*(P.card*t^(k-1)) ∧
      t^k ≤ (Q.image Prod.fst ∪ Q.image Prod.snd).card ∧
      (Q.image Prod.fst ∪ Q.image Prod.snd).card ≤ 2*10^k*t^k ∧
      F.edgeFinset.card ≤ 36*(k+k*k)*10^k*(G.edgeFinset.card*t^(k-1)) ∧
      G.edgeFinset.card*t^(k-1) ≤ C*(2*32^k*F.edgeFinset.card) ∧
      ∀ H : SimpleGraph W, H ≤ F →
        (∀ q ∈ Q, H.edist q.1 q.2 ≤ F.edist q.1 q.2 + ↑(2*k-1 : ℕ)) →
        G.edgeFinset.card*t^(k-1) ≤ C*(2*32^k*H.edgeFinset.card) := by
  intro t n
  obtain ⟨M,s,_,W,inst,F,Q,h⟩ := Amplification.amplification G P hk
  have hm := hard M s.1 (fun p hp => by simpa using s.2 p hp)
  have lo := Nat.mul_le_mul_right (t^(k-1)) hm
  rw [mul_assoc] at lo
  refine ⟨W,inst,F,Q,h.vertices,h.vertices',h.pairs,h.pairs',h.endpoints,h.endpoints',?_,
    lo.trans (Nat.mul_le_mul_left C h.lower),?_⟩
  · exact h.edges.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (card_le_card (edgeFinset_mono s.1))))
  · exact fun H h₁ h₂ => lo.trans (Nat.mul_le_mul_left C (h.hard H ⟨h₁,h₂⟩))

theorem explicit_upper (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ p ∈ P, H.edist p.1 p.2 ≤ G.edist p.1 p.2 + 2) ∧
      H.edgeFinset.card^3 ≤ (10*Fintype.card V)^3 * P.card := by
  obtain ⟨H,h,e⟩ := Amplification.pairwise_two G P
  exact ⟨H,h.1,by simpa using h.2,e⟩

theorem explicit_threshold (k N D : ℕ) (hk : 0 < k) (hd : 0 < D) (hn : D < N) :
    let C := Amplification.Threshold.constant k
    ∃ F : SimpleGraph (Fin N), D*F.edgeFinset.card^k ≤ C^k*N^(k+1) ∧
      ∀ H : SimpleGraph (Fin N), H ≤ F →
      (∀ x y, ↑D ≤ F.edist x y → H.edist x y ≤ F.edist x y + ↑(2*k-1 : ℕ)) →
      N^(k+1) ≤ (C*2^k)^(k+1) * (D*H.edgeFinset.card^k) := by
  obtain ⟨F,hf,h⟩ := Amplification.Threshold.all_sizes hk hd hn
  exact ⟨F,hf,fun H sub sp => h H ⟨sub,sp⟩⟩
#print axioms explicit_main
#print axioms explicit_upper
#print axioms explicit_threshold
end Review
