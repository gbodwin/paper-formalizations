import SubsetFT.RandomSplits
namespace SubsetFT.Uniform
open Std Scale Unlabelled
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n L a : Nat} {G : Rel n} {w : Cost n A} {S : Hit.V n}

def gap (n a m : Nat) := rounds n a * (n/m+1)

theorem enough {m : Nat} (hm : 0 < m) : n ≤ (n/m+1)*m := by
  rw [Nat.succ_mul,Nat.mul_comm (n/m)]
  have := Nat.div_add_mod n m
  have := Nat.mod_lt n hm
  omega

theorem gapCost (n a m : Nat) (le : m ≤ n) : m*gap n a m ≤ 4*rounds n a*n := by
  have e := Nat.mul_div_le n m
  have k : m*(n/m+1) ≤ 4*n := by rw [Nat.mul_succ];omega
  rw [gap,Nat.mul_left_comm,Nat.mul_comm 4,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ k

/-- This property only asks for short-query support. It imposes no
requirement that the sampled vertices hit any particular path. -/
def Store (G : Rel n) (w : Cost n A) (U : Hit.V n) (L : Nat) (D : Edges n) :=
  D.length ≤ U.length*U.length*(4*L) + U.length*(2*n) ∧
    ∀ s t, s ∈ U → t ∈ U → ShortOK true G (refineCost w) L s t D

theorem supplied (nn : Nonnegative G w) (dag : DAG G) (U : Hit.V n) (L : Nat) :
    ∃ D, Store G w U L D :=
  by
    have p : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
    exact Unlabelled.shared p dag U L

theorem complete (nn : Nonnegative G w) {R : Hit.V n} {D : Edges n}
    (split : Splits G w L R) (store : Store G w (S ++ R) L D) :
    Preserves G (keep G D) w (productPairs S S) (General true) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  have sp : Splits G w L (S ++ R) := by
    intro s t f b h l
    obtain ⟨x,e,k⟩ := split h l
    exact ⟨x,List.mem_append_right _ e,k⟩
  refine Preserves.drop (preserves_of_route (fun _ _ e => e.1) ?_)
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,p,le⟩
  obtain ⟨c,h⟩ := shortest (fun _ _ e => pos e.1) p
  obtain ⟨z,q,l⟩ := extend sp store.2 hf (List.mem_append_left _ hs) (List.mem_append_left _ ht) h
  exact ⟨_,q,le_trans l (le_trans (h.2 p) le)⟩

/-- Choose a store for each possible sample before the success event.
Every choice complying with short-query support works on that event. -/
theorem random33 (nn : Nonnegative G w) (dag : DAG G)
    (nd : S.Nodup) (hs : 0 < S.length) (a : Nat)
    (P : Hit.Family n) (simple : ∀ p, p ∈ P → p.Nodup) (count : P.length ≤ queryCount n) :
    let L := gap n a S.length
    (∀ R, ∃ D, Store G w (S ++ R) L D) ∧
    Likely n S.length (n^a) (fun R => Spaced P L R ∧
      ∀ D, Store G w (S ++ R) L D →
        D.length ≤ 68*n*S.length*rounds n a ∧
        Preserves G (keep G D) w (productPairs S S) (General true)) := by
  intro L
  have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  have hd : 0 < rounds n a := by unfold rounds depth; omega
  have hl : 0 < L := Nat.mul_pos hd (Nat.succ_pos _)
  refine ⟨fun R => supplied nn dag _ _,?_⟩
  apply (simultaneous (a:=a) pos (Nat.lt_of_lt_of_le hs sl) sl P simple count hl
    (.inr ⟨_,enough hs,Nat.le_refl _⟩)).imp
  intro R e h
  have size := (mem.mp e).2
  refine ⟨h.1,fun D store => ⟨?_,complete nn h.2 store⟩⟩
  exact Nat.le_trans store.1 (budget (by rw [List.length_append,size];omega)
    (gapCost _ _ _ sl) hd)

theorem signedSample [Neg A] (inv : ∀ x : A, x + -x = 0) (dag : DAG G)
    (w : Cost n A) (nd : S.Nodup) (hs : 0 < S.length) (a : Nat)
    (P : Hit.Family n) (simple : ∀ p, p ∈ P → p.Nodup) (count : P.length ≤ queryCount n) :
    let L := gap n a S.length
    ∃ c, (∀ R, ∃ D, Store G (adjust G c w) (S ++ R) L D) ∧
    Likely n S.length (n^a) (fun R => Spaced P L R ∧
      ∀ D, Store G (adjust G c w) (S ++ R) L D →
        D.length ≤ 68*n*S.length*rounds n a ∧
        Preserves G (keep G D) w (productPairs S S) (General true)) := by
  intro L
  obtain ⟨c,nn⟩ := reweight inv dag w
  obtain ⟨exist,ok⟩ := random33 nn dag nd hs a P simple count
  refine ⟨c,exist,ok.imp ?_⟩
  intro R _ h
  exact ⟨h.1,fun D g => ⟨(h.2 D g).1,removeTax dag (h.2 D g).2⟩⟩
end SubsetFT.Uniform
