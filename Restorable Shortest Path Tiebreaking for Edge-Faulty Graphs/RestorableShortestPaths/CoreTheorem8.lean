import RestorableShortestPaths.CoreExceptional

/-!
# Distributed subsetwise fault-tolerant preservers (Theorem 8)

The graph has finite diameter. All addresses here are the dense local
names in Fin n. Only the owner of a source knows its own initial bit.
The discovery phases do not use the diameter, source count or network
size as inputs. The presentation of the edges indexes the private coin
experiment. The local programs never consult that presentation.

For two failures the edge bound is squared, and for three it is raised
to the eighth power. The eighth-power bound on excess rounds is already
sufficient before adding the nonnegative extra summand in the paper.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local Discovery

variable {n m c i D : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n} {S : Finset (Fin n)} {o : Fin n}

def One (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) : Prop :=
  Bandwidth n c ∧ expense i + (2*2^i) + 1 ≤ 40*D + 1 ∧
    Usually n c (fun a : Draws n m c => Outcome G P D (distribute (ordered edge) a) ∧
      ∀ S, Started P edge (2*2^i) S a)

def Two (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) (S : Finset (Fin n)) : Prop :=
  Channels n c (delay₂ n S.card c) ∧
  Timed n S.card D c 2 3 161 (rounds₂ n S.card c i) ∧
    Usually n c (fun z : Tape₂ n m c S.card => Success₂ G P edge (2*2^i) S z)

def Three (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c i : Nat) (S : Finset (Fin n)) : Prop :=
  Channels n c (delay₃ n S.card c) ∧
  Timed n S.card D c 8 6 25001 (rounds₃ n S.card c i) ∧
    Usually n c (fun z : Tape₃ n m c S.card => Success₃ G P edge (2*2^i) S z)

theorem theorem8_one (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (c : Nat) : One G P edge D c i := by
  classical
  have hh := diameter_positive hc hd hn
  have h₁ := hi.rounds
  have h₂ := hi.size
  refine ⟨bandwidth hn _,by omega,?_⟩
  obtain ⟨he,ho⟩ := order_presentation h
  have hu : Usually n c (fun a : Draws n m c => Good G (ordered edge) a) := by
    unfold Usually
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact failure_count he hn (edge_cap he) c
  apply hu.mono
  intro a hg
  obtain ⟨ρ,hρ⟩ := ATW.generate hg
  have h₀ := hρ [] (by simp [Valid]) (Nat.zero_le _)
  exact ⟨outcome he ho hp hd a hg,fun S =>
    counted_all h₀ (incoming he ho hp a) (fits a (edge_cap he) h₀) hc hi.bound S⟩

theorem theorem8_two (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (hs : 0 < S.card) (c : Nat) : Two G P edge D c i S := by
  have hσ : S.card ≤ n := by simpa using S.card_le_univ
  exact ⟨channels hn hs hσ _ c,timed₂ hi.toBounds (diameter_positive hc hd hn) hs hσ c,
    launch₂ h hp hn hc hi.bound hs c⟩

theorem theorem8_three (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (hi : Census G P o D i) (hs : 0 < S.card) (c : Nat) : Three G P edge D c i S := by
  have hσ : S.card ≤ n := by simpa using S.card_le_univ
  exact ⟨channels₃ hn hs hσ c,timed₃ hi.toBounds (diameter_positive hc hd hn) hs hσ c,
    launch₃ h hp hn hc hi.bound hs c⟩

theorem theorem8 (hp : Input G P) (hc : Connected G) (hd : Diameter G D)
    (S : Finset (Fin n)) (c : Nat) :
    (n < 2 ∧ Trivial G S) ∨
    ∃ o i, o.val = 0 ∧ Census G P o D i ∧
      ∃ m, ∃ edge : Fin m → Arc (Fin n), Presentation G (List.ofFn edge) ∧
        One G P edge D c i ∧
        ((S = ∅ ∧ Trivial G S ∧
          ∀ a : Draws n m (c+5), Started P edge (2*2^i) S a) ∨
          (Two G P edge D c i S ∧ Three G P edge D c i S)) := by
  by_cases hn : 2 ≤ n
  · let o : Fin n := ⟨0,by omega⟩
    obtain ⟨i,hi⟩ := census hp hc hd hn o
    obtain ⟨m,edge,h⟩ := indexed G
    refine Or.inr ⟨o,i,rfl,hi,m,edge,h,theorem8_one h hp hn hc hd hi c,?_⟩
    by_cases hs : S = ∅
    · subst S
      exact Or.inl ⟨rfl,small_sources G (by simp),fun _ => counted_empty _ _ _⟩
    · have hS := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      exact Or.inr ⟨theorem8_two h hp hn hc hd hi hS c,theorem8_three h hp hn hc hd hi hS c⟩
  · exact Or.inl ⟨by omega,tiny G S (by omega)⟩

end RestorableShortestPaths.Distributed.Truncated
