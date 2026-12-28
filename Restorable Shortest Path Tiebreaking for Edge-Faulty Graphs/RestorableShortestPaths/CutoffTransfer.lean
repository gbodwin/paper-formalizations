import RestorableShortestPaths.CutoffBarrier

namespace RestorableShortestPaths.Cutoff
variable {V : Type*} {D : Frame V} {x y z : V} {p q a b r : Route V}
  {h i j k m n : Nat} {e f g : Arc V} {A : Finset V}

theorem Hard.full (bad : Hard D A i h e) (ear : Earlier D A h)
    (pref : Prefix D i x q m) (he : e ∈ q) (wb : Walk D.J x D.t b) (av : Avoids b e) :
    h ≤ m+b.length := by
  by_contra! lt
  exact bad.2 ((ear i e _ lt (pref.join wb le_rfl he av)).mono (by exact Finset.Subset.refl _) le_rfl lt.le)

/-- A shorter completion for a different fault would give an already
retained solution. The retained route also crosses the barrier, so it
can be used at the other cutoff. -/
theorem Barrier.compare (bar : Barrier D j h g q) (ear : Earlier D A h)
    (ne : g.2 ≠ D.t) (lk : k < j) (hi : Hard D A i h e) (he : e ∈ q)
    (hk : Hard D A k h f) (hf : f ∈ q)
    (pm : Prefix D i g.2 q m) (wb : Walk D.J g.2 D.t b) (ab : Avoids b e) (len : m+b.length ≤ h)
    (pn : Prefix D k g.2 q n) (wr : Walk D.J g.2 D.t r) (ar : Avoids r f)
    (lr : n+r.length ≤ h) : r.length ≤ b.length := by
  by_contra! lt
  have short : n+b.length < h := by omega
  -- Use the prefix at k and the cheaper suffix from i.
  have solve := ear k e _ short (pn.join wb le_rfl he ab)
  obtain ⟨p,⟨d,hd,s,hs,w,l⟩,av,y,hy,last⟩ := solve
  obtain ⟨a,c,rfl,wa,wc,clean,_⟩ := bar.split lk w hd hs (l.trans short.le)
  have pref : Prefix D k g.2 q (d+a.length) := ⟨d,hd,s,a,hs,wa,rfl,clean⟩
  have bound := hk.full ear pref hf wr ar
  have hne : c ≠ [] := fun hc => ne (Walk.nil_eq (hc ▸ wc : Walk D.J g.2 D.t []))
  apply hi.2
  apply pm.save wc _ he (avoids_append.mp av).2 hy (suffix_last last hne)
  simp only [List.length_append] at l
  omega

theorem Barrier.hard_on_tail (bar : Barrier D j h g q) (lt : i < j)
    (he : Ends q y D.t) (hy : y ∈ A) (bad : Hard D A i h f) : ¬ Avoids q f := by
  obtain ⟨p,hp,av⟩ := bad.1
  obtain ⟨a,b,_,rfl,_,wb,_,_⟩ := bar.tail lt hp
  intro avoid
  have touch : g.2 ∈ vertices D.t (a++b) := by
    simp only [vertices,List.map_append,List.append_assoc]
    exact List.mem_append_right _ wb.start_mem
  exact no_switch bad hp av touch bar.shortest avoid he hy

theorem Barrier.shared [DecidableEq V] (bar : Barrier D j h g q) (ear : Earlier D A h)
    (ne : g.2 ≠ D.t) (li : i < j) (lk : k < j)
    (hi : Hard D A i h e) (he : e ∈ q) (hk : Hard D A k h f) (hf : f ∈ q)
    (hp : Fits D i h p) (av : Avoids p e) (af : Avoids p f) (last : Ends p z D.t) :
    Saved D (insert z A) k h f := by
  obtain ⟨a,b,m,rfl,pm,wb,lb,_⟩ := bar.tail li hp
  obtain ⟨p',hp',av'⟩ := hk.1
  obtain ⟨a',r,n,rfl,pn,wr,lr,_⟩ := bar.tail lk hp'
  have bb := bar.compare ear ne li hk hf hi he pn wr (avoids_append.mp av').2 lr
    pm wb (avoids_append.mp av).2 lb
  have hn : b ≠ [] := fun eq => ne (Walk.nil_eq (eq ▸ wb : Walk D.J g.2 D.t []))
  exact pn.save wb (by omega) hf (avoids_append.mp af).2 (Finset.mem_insert_self ..)
    (suffix_last last hn)

end RestorableShortestPaths.Cutoff
