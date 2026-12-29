import SubsetFT.CoreFailure
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

def landmarks (p : Fin n) : Hit.V n :=
  (List.finRange (p.val+1)).map fun i => ⟨i.val,by omega⟩

theorem sample (p : Fin n) : (landmarks p).Nodup ∧ (landmarks p).length = p.val+1 ∧
    ∀ i, i ∈ landmarks p ↔ i.val ≤ p.val := by
  refine ⟨?_,by simp [landmarks],?_⟩
  · unfold landmarks List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b ne eq
    exact ne (Fin.ext (congrArg (fun i : Fin n => i.val) eq))
  intro i
  simp only [landmarks,List.mem_map,List.mem_finRange,true_and,Fin.ext_iff]
  exact ⟨by rintro ⟨j,h⟩; omega,fun h => ⟨⟨i.val,by omega⟩,rfl⟩⟩

def HitsAll (p : Fin n) (w : Cost n A) (L : Nat) (R : Hit.V n) :=
  ∀ i j f m, Pick (cut (graph p) f) w i j m → Spaced [i::m] L R

omit [Scale A] in
theorem allWindows (hp : 3 ≤ p.val) (hl : 2 ≤ L) : HitsAll p w L (landmarks p) := by
  intro i j f m q a ha b X c eq len
  obtain rfl := List.mem_singleton.mp ha
  cases X with
  | nil => simp at len;omega
  | cons u X =>
    cases X with
    | nil => simp at len;omega
    | cons v X =>
      have edge : graph p u v := (arcIn q.choose_spec.1 ⟨b,X++c,eq⟩).1
      by_cases hu : u.val ≤ p.val
      · exact ⟨u,((sample p).2.2 u).mpr hu,by simp⟩
      refine ⟨v,((sample p).2.2 v).mpr ?_,by simp⟩
      simp only [graph,up,Fin.ext_iff] at edge
      omega

/-- On this family all suffixes are empty. The explicit intact trees
in the repaired core suffice under the same hitting event. -/
theorem repaired (hs : s.val = 0) (len : L+2 < p.val)
    (pos : Positive (graph p) w)
    (pr : projects (graph p) (unit n) w) (un : Unique (graph p) w)
    (hit : HitsAll p w L R) :
    Preserves (graph p) (Suffix.H₁ (graph p) w ([s] ++ R)) (unit n)
      (productPairs [s] (leaves p)) (single true true) := by
  have sub : Sub (Used (graph p) w [s] (leaves p)) (Suffix.H₁ (graph p) w ([s] ++ R)) := by
    intro i j e
    exact (Suffix.inclusion pos pr un hit e).elim id
      (fun k => False.elim (emptySuffix hs len pos k))
  apply preserves_of_route Suffix.subCore
  rintro f hf i j ⟨hi,hj⟩ b ⟨d,r,le⟩
  obtain ⟨_,q⟩ := recost (w := w) r
  obtain ⟨m,a,g,h⟩ := existsPick (G := cut (graph p) f) (w := w)
    (fun _ _ e => pos e.1) q
  obtain ⟨_,z,opt⟩ := pr (cutSub _ _) g h
  refine ⟨_,list_to_walk (routeOn z ?_),Nat.le_trans (opt.2 r) le⟩
  exact fun _ _ e => ⟨sub ⟨i,j,f,m,hi,hj,hf,⟨a,g,h⟩,e⟩,(arcIn g e).2⟩

/-- A single consistent selector before the sample. Every undersized
sample fails for the bare construction, including an explicit sample
hitting every window of every selected path. -/
theorem separation (hs : s.val = 0) (hl : 2 ≤ L) (len : L+2 < p.val)
    (many : 2*(p.val+1) < n) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive (graph p) W ∧ Regime false (graph p) W ∧ projects (graph p) (unit n) W ∧
      Unique (graph p) W ∧ (∀ H, Sub H (graph p) → Consistent (Pick H W)) ∧
      (∀ D : Hit.V n, D.length < (leaves p).length →
        Preserves (graph p) (bare p W s D) (unit n) (productPairs ([s]++D) ([s]++D))
          (single false true) ∧
        (¬∃ T, Out (graph p) T (unit n) s ∧ Sub T (bare p W s D)) ∧ Fails p W s D L) ∧
      (landmarks p).Nodup ∧ (landmarks p).length < (leaves p).length ∧
      HitsAll p W L (landmarks p) ∧ Fails p W s (landmarks p) L ∧
      Preserves (graph p) (Suffix.H₁ (graph p) W ([s] ++ landmarks p))
        (unit n) (productPairs [s] (leaves p)) (single true true) := by
  obtain ⟨B,z,ad,le,sc,W,pos,sy,pr,un,c⟩ :=
    theorem11 (G := graph p) (w := unit n) (fun _ _ _ => by simp [unit])
  have mode : Regime false (graph p) W :=
    ⟨by simp,fun _ => ⟨((shape p).2 rfl).1,sy ((shape p).2 rfl).2⟩⟩
  have hit : HitsAll p W L (landmarks p) := allWindows (by omega) hl
  have small : (landmarks p).length < n-(p.val+1) := by rw [(sample p).2.1];omega
  refine ⟨B,z,ad,le,sc,W,pos,mode,pr,un,c,?_,(sample p).1,by rwa [(targets p).2.1],
    hit,fails hs len pos pr small,repaired hs len pos pr un hit⟩
  intro D size
  rw [(targets p).2.1] at size
  exact ⟨valid pos mode pr _,noBFS hs len pos pr size,fails hs len pos pr size⟩

end SubsetFT.LeafCore
