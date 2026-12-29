import SubsetFT.Confined
namespace SubsetFT.Multi
open Sharp Directed Rect
variable {n L : Nat} {G R : Rel n} {s t x : Fin n} {p : Fin n → Fin n}
variable {dV : Bool} {B : Edges n} {S : Hit.V n}

theorem short_hard (out : Out G (tree G p) (unit n) s) (back : InTree G R (unit n) t)
    (small : Within (cut G (fault p dV x)) (unit n) s t (level G s t + L))
    (y : Fin n) (i j a : Nat)
    (h : Hard G (tree G p) R (unit n) s t (fault p dV x) y)
    (left : Walk (cut G (fault p dV x)) (unit n) s y i)
    (right : Walk (cut G (fault p dV x)) (unit n) y t j)
    (best : Best (cut G (fault p dV x)) (unit n) s t a) (le : i+j ≤ a) :
    y ∈ (Frame.mk G s p).patch L x := by
  have xy := (location (positive G) out back h).1
  obtain ⟨b,_,xt,st⟩ := onPath (belongs (positive G) out h.1)
  obtain ⟨_,_,_,sy⟩ := onPath xy
  obtain ⟨d,e,_,xt',yt,_⟩ := obstruct (positive G) back.1 (fun z => back.2 z)
    h.2.2.2.2 h.2.2.1 (atHead p dV x)
  have := xt'.unique xt
  have := yt.2 (right.mono (cutSub _ _))
  have := sy.2 (left.mono (cutSub _ _))
  obtain ⟨_,w,k⟩ := small
  have := best.2 w
  rw [rank st] at k
  apply Frame.patch_mem.mpr
  refine ⟨xy,?_⟩
  change near L (level G s y) (level G s x)
  rw [rank sy]
  unfold near
  omega

theorem assign (vertex : Bool) (start : Initial G (unit n) s S p B)
    (ht : t ∈ S) (far : Far (corridor G s t p) L B) (P : Fin n → Prop)
    (ok : Below G (unit n) s p x t → P x ∧
      ∀ v, Below G (unit n) s p x v → ¬Below G (unit n) s p v t → ¬P v) :
    Local (avoid G P) (unit n) ((Frame.mk G s p).patch (L+2) x)
      (job G (unit n) s t (fault p vertex x) B) := by
  let f := fault p vertex x
  have free : ∀ X : Edges n, X.length ≤ 2 → Supports G (unit n) s t f (X ++ B) →
      Local (avoid G P) (unit n) ((Frame.mk G s p).patch (L+2) x) (job G (unit n) s t f B) := by
    intro X len works
    refine ⟨X,s,s,0,len,⟨.nil,fun _ _ => Nat.zero_le _⟩,.nil,fun U _ => Supports.more works ?_⟩
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  by_cases rel : Relevant G (tree G p) (unit n) s t (fault p vertex x)
  · obtain ⟨R,back,cr⟩ := start.2.2 t ht
    by_cases small : Within (cut G (fault p vertex x)) (unit n) s t (level G s t + (L+2))
    · obtain ⟨px,no⟩ := ok (belongs (positive G) start.1 rel)
      have sub : Sub (avoid G P) (cut G (fault p vertex x)) := by
        intro i j e
        refine ⟨e.1,Classical.byContradiction (fun no => ?_)⟩
        rcases atHead p vertex x i j no with rfl|rfl
        · exact e.2.1 px
        · exact e.2.2 px
      refine confined (positive G) start.1 back start.2.1 cr rel sub ?_ (short_hard start.1 back small)
      have safe : ∀ y, Hard G (tree G p) R (unit n) s t (fault p vertex x) y → ¬P y := by
        intro y hy
        obtain ⟨l,r⟩ := location (positive G) start.1 back hy
        exact no y l r
      exact fun _ _ e i j => ⟨e,safe _ i,safe _ j⟩
    obtain ⟨r,sound,bound,works⟩ := farReduce L start.1 back start.2.1 cr rel
    have lt : L < r.len := Nat.lt_of_not_ge (fun le => small (bound le))
    apply free r.extra sound.1
    apply Supports.more (works B (far _ _ _ sound.2.1 lt))
    simp [List.subset_def]
  apply free [] (by simp)
  rintro b ⟨d,q,le⟩
  have k : Via G (tree G p) (unit n) s t f :=
    Classical.byContradiction (fun no => rel ⟨⟨d,q⟩,no⟩)
  obtain ⟨c,r,lc⟩ := k.route q start.1.1 (L := [] ++ B)
    (fun _ _ e => List.mem_append_right _ (start.2.1 _ _ e))
  exact ⟨_,r,Nat.le_trans lc le⟩
end SubsetFT.Multi
