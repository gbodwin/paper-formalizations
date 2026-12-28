import RestorableShortestPaths.PortCausality

namespace CheckDelivery
open RestorableShortestPaths Distributed Truncated Local Discovery Blocks
variable {n m D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
  {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

theorem both (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Preserved₂ G P edge D S (PortExecution.outputs₂ P edge c) ∧
    Preserved₃ G P edge D S (PortExecution.outputs₃ P edge c) ∧
    Spanned₂ G P edge D c (PortExecution.outputs₂ P edge (c+2)) ∧
    Spanned₃ G P edge D c (PortExecution.outputs₃ P edge (c+2)) := by
  obtain ⟨p,q⟩ := PortExecution.preserver h hp hn hc hd hs c
  exact ⟨p,q,PortExecution.spanner h hp hn hd c⟩

theorem relay_port {H B σ : Nat} {x : Fin n} {other : Neighbors n}
    {R R' : PortRelay.Tables n} {U V : Memory n (addresses₁ n)}
    (ports : P x = other x) (localMemory : ∀ i, U i x = V i x)
    (base : ∀ y, y=x ∨ y ∈ P x → ∀ s, R s y = R' s y)
    (j : Nat) (earlier : ∀ k, k<j → ∀ y ∈ P x,
      PortRelay.outgoing P R U H B σ k y = PortRelay.outgoing other R' V H B σ k y) :
    PortRelay.outgoing P R U H B σ j x = PortRelay.outgoing other R' V H B σ j x :=
  PortRelay.batch_local ports localMemory (base x (.inl rfl))
    (fun y hy => base y (.inr hy)) j (fun y hy k hk => earlier k hk y hy)

#print axioms both
#print axioms relay_port
#print axioms PortMarks.advance_local
#print axioms RawQueue.sends_local
end CheckDelivery
