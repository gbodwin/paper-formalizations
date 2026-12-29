import SubsetFT.LeafParameters
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- Arbitrarily large instances, same selector and same sample.
The bare core fails for every draw within the indicated budgets.
With probability at least 1−1/n the full spacing condition holds and
adding the original trees restores correctness on that very draw. -/
theorem missingTrees (C N : Nat) :
    ∃ (n : Nat) (p s : Fin n) (B : Type) (_ : Zero B) (_ : Add B)
      (_ : LE B) (_ : Scale B) (W : Cost n B),
      let T := leaves p
      let L := cutoff n (1*T.length) n
      let m := sampleSize n 1 L
      N < n ∧ s.val = 0 ∧ T.Nodup ∧ 0 < T.length ∧ 2 ≤ L ∧
      Positive (graph p) W ∧ Regime false (graph p) W ∧ projects (graph p) (unit n) W ∧
      Unique (graph p) W ∧ (∀ H, Sub H (graph p) → Consistent (Pick H W)) ∧
      (∀ R : Hit.V n, R.length ≤ max m (C*height n*(n/L+1)) →
        Preserves (graph p) (bare p W s R) (unit n) (productPairs ([s]++R) ([s]++R))
          (single false true) ∧
        (¬∃ U, Out (graph p) U (unit n) s ∧ Sub U (bare p W s R)) ∧ Fails p W s R L) ∧
      Likely n m n (fun R => HitsAll p W L R ∧ Fails p W s R L ∧
        Preserves (graph p) (Suffix.H₁ (graph p) W ([s]++R)) (unit n)
          (productPairs [s] T) (single true true)) := by
  obtain ⟨n,p,hn,hl,len,many,rate,budget⟩ := parameters C N
  let s : Fin n := ⟨0,by omega⟩
  let T := leaves p
  let L := cutoff n (1*T.length) n
  let m := sampleSize n 1 L
  obtain ⟨B,z,ad,le,sc,W,pos,mode,pr,un,c,each,_⟩ :=
    separation (s := s) rfl hl len many
  have ht : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le _) budget
  refine ⟨n,p,s,B,z,ad,le,sc,W,hn,rfl,(targets p).1,ht,hl,pos,mode,pr,un,c,?_,?_⟩
  · intro R small
    exact each R (Nat.lt_of_le_of_lt small (Nat.max_lt.mpr ⟨budget,rate⟩))
  have q := (randomRectangle pos mode pr un (S := [s]) (T := T)
    (by simp) (targets p).1 (by simpa) 1).2
  rw [Nat.pow_one] at q
  apply q.imp
  intro R draw good
  have size : R.length = m := (mem.mp draw).2
  have hit : HitsAll p W L R := good.1
  exact ⟨hit,(each R (Nat.lt_of_le_of_lt (Nat.le_of_eq size) budget)).2.2,repaired rfl len pos pr un hit⟩

end SubsetFT.LeafCore
