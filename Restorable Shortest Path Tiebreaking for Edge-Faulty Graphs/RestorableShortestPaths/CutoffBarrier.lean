import RestorableShortestPaths.CutoffRoutes

namespace RestorableShortestPaths.Cutoff
variable {V : Type*} {D : Frame V} {J : Graph V} {s t x y u v : V}
  {p q a b r : Route V} {h i j k : Nat} {e f g : Arc V} {A B : Finset V}

theorem avoids_tail (bad : Hard D A i h e) (hp : Fits D i h p) (av : Avoids p e)
    (hs : Shortest D.J u D.t q) (aq : Avoids q e)
    (he : Ends (a++q) y D.t) (hy : y ∈ A) (hf : f ∈ q) : Avoids p f := by
  by_contra hn
  obtain ⟨k,hk,s,hs',w,len⟩ := hp
  have hu : f.1 ∈ vertices D.t p := by
    rcases not_avoids.mp hn with hm|hm
    · exact (w.arc_ends hm).1
    · exact (w.arc_ends hm).2
  obtain ⟨l,r,rfl,wl,hf',wr⟩ := hs.walk.cutArc hf
  have short := hs.right wl (.cons hf' wr)
  rw [← List.append_assoc] at he
  exact no_switch bad ⟨k,hk,s,hs',w,len⟩ av hu short (avoids_append.mp aq).2
    (suffix_last he (by simp)) hy

/-- Every admissible walk with cutoff below j passes through the
downstream endpoint of the distinguished fault g. -/
structure Barrier (D : Frame V) (j h : Nat) (g : Arc V) (q : Route V) : Prop where
  shortest : Shortest D.J g.2 D.t q
  avoids : Avoids q g
  blocked : ∀ i, i < j → ¬ Possible D i h g

structure Prefix (D : Frame V) (i : Nat) (x : V) (q : Route V) (d : Nat) : Prop where
  path : ∃ k ≤ i, ∃ s a, D.entry k s ∧ Walk D.J s x a ∧ k+a.length=d ∧
    ∀ f ∈ q, Avoids a f

theorem Prefix.join {d : Nat} (pref : Prefix D i x q d)
    (hb : Walk D.J x D.t b) (hl : d+b.length ≤ h) (hf : f ∈ q) (hav : Avoids b f) :
    Possible D i h f := by
  obtain ⟨k,hk,s,a,hs,wa,rfl,clean⟩ := pref.path
  exact ⟨a++b,⟨k,hk,s,hs,wa.append hb,by simpa [Nat.add_assoc] using hl⟩,
    avoids_append.mpr ⟨clean _ hf,hav⟩⟩

theorem Prefix.save {d : Nat} (pref : Prefix D i x q d)
    (hb : Walk D.J x D.t b) (hl : d+b.length ≤ h) (hf : f ∈ q) (hav : Avoids b f)
    (hy : y ∈ A) (he : Ends b y D.t) : Saved D A i h f := by
  obtain ⟨k,hk,s,a,hs,wa,rfl,clean⟩ := pref.path
  exact ⟨a++b,⟨k,hk,s,hs,wa.append hb,by simpa [Nat.add_assoc] using hl⟩,
    avoids_append.mpr ⟨clean _ hf,hav⟩,y,hy,append_last _ he⟩

theorem Barrier.split (bar : Barrier D j h g q) (lt : i < j)
    (w : Walk D.J s D.t p) (hk : k ≤ i) (hs : D.entry k s) (len : k+p.length ≤ h) :
    ∃ a b, p=a++b ∧ Walk D.J s g.2 a ∧ Walk D.J g.2 D.t b ∧
      (∀ f ∈ q, Avoids a f) ∧ Ends a g.1 g.2 := by
  obtain ⟨u,a,b,rfl,wa,wb,hu,hout⟩ := first_touch w q
  obtain ⟨l,r,eq,wl,wr⟩ := bar.shortest.walk.cutVertex hu
  have ha : ¬ Avoids a g := by
    intro hav
    have opt := bar.shortest
    rw [eq] at opt
    have le := (opt.right wl wr).min _ wb
    have av := bar.avoids
    rw [eq] at av
    apply bar.blocked i lt
    refine ⟨a++r,⟨k,hk,s,hs,wa.append wr,?_⟩,avoids_append.mpr ⟨hav,(avoids_append.mp av).2⟩⟩
    simp only [List.length_append] at len ⊢
    omega
  have hm : g ∈ a := (not_avoids.mp ha).resolve_right (fun m => hout _ m bar.shortest.walk.start_mem)
  obtain ⟨l',r',rfl,_,_,ww⟩ := wa.cutArc hm
  have hnil : r'=[] := by
    by_contra ne
    have hh' : g.2 ∈ r'.map Prod.fst := by
      cases ww with
      | nil => contradiction
      | cons => exact List.mem_cons_self
    obtain ⟨z,hz,eqz⟩ := List.mem_map.mp hh'
    exact hout z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      (eqz.symm ▸ bar.shortest.walk.start_mem)
  subst r'
  obtain rfl := ww.nil_eq
  exact ⟨_,b,rfl,wa,wb,fun _ hf => clean bar.shortest.walk hout hf,⟨l',rfl⟩⟩

theorem Barrier.tail (bar : Barrier D j h g q) (lt : i < j) (hp : Fits D i h p) :
    ∃ a b d, p=a++b ∧ Prefix D i g.2 q d ∧ Walk D.J g.2 D.t b ∧ d+b.length≤h ∧
      Ends a g.1 g.2 := by
  obtain ⟨k,hk,s,hs,w,len⟩ := hp
  obtain ⟨a,b,rfl,wa,wb,ca,last⟩ := bar.split lt w hk hs len
  exact ⟨a,b,k+a.length,rfl,⟨k,hk,s,a,hs,wa,rfl,ca⟩,wb,
    by simpa [Nat.add_assoc] using len,last⟩

end RestorableShortestPaths.Cutoff
