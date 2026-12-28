import RestorableShortestPaths.CoreFrameOutputs

/-!
# Application interface for local receivers

The receiver may behave arbitrarily on failed tapes. Every draw produces
an output through the same local approval rule. The proof of the mean
edge count uses that actual output on every draw.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

open Local Discovery RestorableShortestPaths.Distributed.Additive

variable {n m σ c j D : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

abbrev Decoder₂ (n m c : Nat) :=
  {σ : Nat} → Nat → Finset (Fin n) → Tape₂ n m c σ → Notices n
abbrev Decoder₃ (n m c : Nat) :=
  {σ : Nat} → Nat → Finset (Fin n) → Tape₃ n m c σ → Notices n

def Correct₂ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (v : Decoder₂ n m c) : Prop :=
  ∀ {σ j S} {z : Tape₂ n m c σ}, Certified₂ G P edge j S z → v j S z = final₂ P edge j S z

def Correct₃ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (v : Decoder₃ n m c) : Prop :=
  ∀ {σ j S} {z : Tape₃ n m c σ}, Certified₃ G P edge j S z → v j S z = final₃ P edge j S z

def Preserved₂ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D : Nat) (S : Finset (Fin n)) (v : Decoder₂ n m c) : Prop :=
  let j := pipeline n S.card D 2
  Usually n c (fun z : Tape₂ n m c S.card =>
    Success₂ G P edge D S z ∧ Result G S 2 S.card 2 edge₂ (accepted P (v j S z)))

def Preserved₃ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D : Nat) (S : Finset (Fin n)) (v : Decoder₃ n m c) : Prop :=
  let j := pipeline n S.card D 8
  Usually n c (fun z : Tape₃ n m c S.card =>
    Success₃ G P edge D S z ∧ Result G S 3 S.card 8 edge₃ (accepted P (v j S z)))

def Spanned₂ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c : Nat) (v : Decoder₂ n m (c+2)) : Prop :=
  let j := pipeline n (quota n 2 c) D 2
  let vote := fun z : Coin n 2 × Random₂ n m c => v j (Sample.centers z.1) z.2
  Joint (α := Random₂ n m c) G P 2 c 2 edge₂
    (fun z => accepted P (vote z)) vote
    (fun z => Certified₂ G P edge j (Sample.centers z.1) z.2)

def Spanned₃ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c : Nat) (v : Decoder₃ n m (c+2)) : Prop :=
  let j := pipeline n (quota n 8 c) D 8
  let vote := fun z : Coin n 8 × Random₃ n m c => v j (Sample.centers z.1) z.2
  Joint (α := Random₃ n m c) G P 8 c 3 edge₃
    (fun z => accepted P (vote z)) vote
    (fun z => Certified₃ G P edge j (Sample.centers z.1) z.2)

theorem Correct₂.preserve {v : Decoder₂ n m c} (hv : Correct₂ G P edge v)
    (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) :
    Preserved₂ G P edge D S v := by
  apply (launch₂ h hp hn hc hd hs c).mono
  intro z hz
  refine ⟨hz,?_⟩
  rw [hv hz.2.1]
  exact accepted_result hp hz.2.2 hz.2.1.2

theorem Correct₃.preserve {v : Decoder₃ n m c} (hv : Correct₃ G P edge v)
    (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) :
    Preserved₃ G P edge D S v := by
  apply (launch₃ h hp hn hc hd hs c).mono
  intro z hz
  refine ⟨hz,?_⟩
  rw [hv hz.2.1]
  exact accepted_result hp hz.2.2 hz.2.1.2.2

theorem Correct₂.span {v : Decoder₂ n m (c+2)} (hv : Correct₂ G P edge v)
    (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n) (hd : Diameter G D) :
    Spanned₂ G P edge D c v := by
  obtain ⟨hq,hle,_⟩ := quota_bound hn 2 c
  unfold Spanned₂
  apply joint hn hp (by decide) (by decide)
  intro a ha
  apply (certified₂ h hp hn hd hq hle ha (Nat.le_refl _) (c+2)).mono
  intro z hz
  refine ⟨hz,?_,accepted_known hp _⟩
  have hv' := hv hz
  dsimp only at hv' ⊢
  rw [hv']
  exact accepted_result hp (hz.known hp) hz.2

theorem Correct₃.span {v : Decoder₃ n m (c+2)} (hv : Correct₃ G P edge v)
    (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n) (hd : Diameter G D) :
    Spanned₃ G P edge D c v := by
  obtain ⟨hq,hle,_⟩ := quota_bound hn 8 c
  unfold Spanned₃
  apply joint hn hp (by decide) (by decide)
  intro a ha
  apply (certified₃ h hp hn hd hq hle ha (Nat.le_refl _) (c+2)).mono
  intro z hz
  refine ⟨hz,?_,accepted_known hp _⟩
  have hv' := hv hz
  dsimp only at hv' ⊢
  rw [hv']
  exact accepted_result hp (hz.known hp) hz.2.2

end RestorableShortestPaths.Distributed.Truncated.Blocks
