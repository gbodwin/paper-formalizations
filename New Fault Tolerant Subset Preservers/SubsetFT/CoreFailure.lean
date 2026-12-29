import SubsetFT.BranchFault
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- The bare core is the exact undirected vertex-fault union from the
checked Theorem 14, *including* every intact W × W path. -/
def bare (p : Fin n) (w : Cost n A) (s : Fin n) (R : Hit.V n) :=
  Draw.preserved (graph p) w ([s] ++ R)

/-- Give H₂ both orientations and use the intended S × T endpoints. -/
def store (p : Fin n) (w : Cost n A) (s : Fin n) (R : Hit.V n) (L : Nat) : Rel n :=
  fun u v => bare p w s R u v ∨ Suffix.H₂ (graph p) w [s] (leaves p) L u v ∨
    Suffix.H₂ (graph p) w [s] (leaves p) L v u

theorem absent (hs : s.val = 0) (len : L+2 < p.val)
    (pos : Positive (graph p) w) (ht : p.val < t.val) (miss : t ∉ R) :
    ∀ i, ¬store p w s R L i t := by
  rintro i (h|h|h)
  · have m : t ∉ [s] ++ R := by simp [miss,show t ≠ s by omega]
    exact (omitted pos (pendant (by omega) ht) m h).2 rfl
  · exact emptySuffix hs len pos h
  · exact emptySuffix hs len pos h

def Fails (p : Fin n) (w : Cost n A) (s : Fin n) (R : Hit.V n) (L : Nat) :=
  let J := store p w s R L
  (¬Out (graph p) J (unit n) s) ∧
  (¬Preserves (graph p) J (unit n) (productPairs [s] (leaves p)) (single false true)) ∧
  ∃ t x k l, t ∈ leaves p ∧ t ∉ R ∧
    Pick (graph p) w s t k ∧ x ∈ s::k ∧ x ≠ s ∧ x ≠ t ∧
    ¬Within (graph p) (unit n) x t L ∧
    Pick (cut (graph p) (.vertex x)) w s t l ∧ L < l.length ∧
    Walk (cut (graph p) (.vertex x)) (unit n) s t p.val ∧
    (∀ d, ¬Within (cut J (.vertex x)) (unit n) s t d)

/-- Lines 669–681. Failure is deterministic whenever fewer leaves
than targets can be sampled. No probability argument is needed. -/
theorem fails (hs : s.val = 0) (len : L+2 < p.val)
    (pos : Positive (graph p) w) (pr : projects (graph p) (unit n) w)
    (small : R.length < n-(p.val+1)) : Fails p w s R L := by
  have missing : ∃ t, t ∈ leaves p ∧ t ∉ R := by
    apply Classical.byContradiction
    intro no
    have sub : leaves p ⊆ R := fun t h => Classical.byContradiction (fun m => no ⟨t,h,m⟩)
    have b := (targets p).1.length_le_of_subset sub
    rw [(targets p).2.1] at b
    omega
  obtain ⟨t,mem,miss⟩ := missing
  have ht := ((targets p).2.2 t).mp mem
  let J := store p w s R L
  have no : ∀ {d}, ¬Walk J (unit n) s t d := by
    intro d q
    have ne : s ≠ t := by omega
    have block : ∀ i, ¬J i t := absent hs len pos ht miss
    cases q with
    | nil => exact ne rfl
    | step _ e => exact block _ e
  obtain ⟨x,k,l,orig,hit,ns,nt,farX,farS,q,now⟩ := relevant hs len ht pos
  have vanish : ∀ d, ¬Within (cut J (.vertex x)) (unit n) s t d := by
    rintro d ⟨_,a,_⟩
    exact no (a.mono (cutSub _ _))
  refine ⟨?_,?_,t,x,k,l,mem,miss,orig,hit,ns,nt,farX,now,?_,q,vanish⟩
  · intro out
    obtain ⟨_,h⟩ := shortest (w := unit n) (fun _ _ _ => by simp [unit]) (intact hs (by omega) ht)
    exact no (out.2 h)
  · intro good
    exact vanish p.val ((good.2 (.vertex x) rfl s t ⟨by simp,mem⟩ p.val).mp
      ⟨_,q,Nat.le_refl _⟩)
  · have r := Suffix.optimalHops pr (cutSub _ _) now
    exact Nat.lt_of_not_ge (fun le => farS ⟨_,r.1.mono (cutSub _ _),le⟩)

theorem noBFS (hs : s.val = 0) (len : L+2 < p.val)
    (pos : Positive (graph p) w) (pr : projects (graph p) (unit n) w)
    (small : R.length < n-(p.val+1)) :
    ¬∃ T, Out (graph p) T (unit n) s ∧ Sub T (bare p w s R) := by
  rintro ⟨T,out,sub⟩
  apply (fails hs len pos pr small).1
  refine ⟨?_,fun _ _ h => (out.2 h).mono (fun _ _ e => .inl (sub e))⟩
  rintro u v (e|e|e)
  · have sym := (shape p).2 rfl
    rcases e with ⟨_,_,_,_,_,_,_,⟨_,q,_⟩,a⟩|⟨_,_,_,_,_,_,_,⟨_,q,_⟩,a⟩
    · exact (arcIn q a).1
    · exact sym.2.1 (arcIn q a).1
  · exact False.elim (emptySuffix hs len pos e)
  · exact False.elim (emptySuffix hs len pos e)

end SubsetFT.LeafCore
