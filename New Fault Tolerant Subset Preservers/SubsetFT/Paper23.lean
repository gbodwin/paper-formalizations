import SubsetFT.Oriented
namespace SubsetFT.Suffix
open Std Scale Select Review Rect Uniform
variable {n : Nat} {G : Rel n} {S T : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {dir : Bool}

theorem viaSuffix (pos : Positive G w) (mode : Regime dir G w)
    (proj : projects G (unit n) w) (un : Unique G w)
    (ndS : S.Nodup) (ndT : T.Nodup) :
    ∃ D, Covers dir (Chosen dir G w S T) D ∧
      D.length^3 ≤ Suffix.cap dir n 1 (S.length*T.length) := by
  by_cases hp : 0 < S.length*T.length
  · by_cases hn : 1 < n
    · have ok := orientedSample pos mode proj un ndS ndT hp 1
      obtain ⟨_,_,h⟩ := someGood ok (by simpa)
      exact covered h
    have small : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
    have no : ∀ i, ¬G i i := by
      cases dir with
      | true => exact fun _ e => mode.1 rfl e ⟨_,.nil⟩
      | false => exact (mode.2 rfl).1
    refine ⟨[],?_,Nat.zero_le _⟩
    intro i j h
    obtain rfl := small i j
    exact False.elim (no _ ((projected pos mode proj S T).2.1 h))
  have empty : ∀ i j, ¬Used G w S T i j := by
    rintro i j ⟨_,_,_,_,hs,ht,_⟩
    exact hp (Nat.mul_pos (List.length_pos_of_mem hs) (List.length_pos_of_mem ht))
  exact ⟨[],fun _ _ h => False.elim (h.elim (empty _ _) (fun g => empty _ _ g.2)),Nat.zero_le _⟩

/-- The original core plus suffix method, with orientation chosen before
sampling. The same selection works even when the construction runs backwards. -/
theorem paper23and34 (mode : Regime dir G (unit n)) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive G W ∧ Regime dir G W ∧ projects G (unit n) W ∧ Unique G W ∧
      (∀ H, Sub H G → Consistent (Pick H W)) ∧
      ∀ S T : Hit.V n, S.Nodup → T.Nodup →
        let H := Chosen dir G W S T
        (dir = false → Symm H) ∧ Preserves G H (unit n) (productPairs S T) (single true true) ∧
        ∃ D, Covers dir H D ∧ D.length^3 ≤ Suffix.cap dir n 1 (S.length*T.length) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,proj,un,c⟩ := theorem11 (Rect.positive G)
  have r : Regime dir G W := ⟨mode.1,fun h => ⟨(mode.2 h).1,sy (mode.2 h).2⟩⟩
  refine ⟨B,z,ad,le,sc,W,p,r,proj,un,c,?_⟩
  intro S T ndS ndT H
  obtain ⟨sym,pr⟩ := projected p r proj S T
  exact ⟨sym,pr,viaSuffix p r proj un ndS ndT⟩
end SubsetFT.Suffix
