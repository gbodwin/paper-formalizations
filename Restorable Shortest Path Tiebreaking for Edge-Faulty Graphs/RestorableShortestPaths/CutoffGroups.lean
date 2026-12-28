import RestorableShortestPaths.CutoffTransfer

namespace RestorableShortestPaths.Cutoff
variable {V : Type*} {D : Frame V} {x y z : V} {p q a b r : Route V}
  {h i j k : Nat} {e f g : Arc V} {A : Finset V}

theorem Saved.swap (hp : Saved D A j h e) : Saved D A j h e.swap := by
  simpa only [Saved,avoids_swap] using hp

theorem first_member (P : Arc V → Prop) (hit : ∃ e ∈ r, P e) :
    ∃ a g b, r=a++g::b ∧ P g ∧ ∀ f ∈ r, P f → f=g ∨ f ∈ b := by
  obtain ⟨a,g,b,rfl,hg,ha⟩ := first_arc P hit
  refine ⟨a,g,b,rfl,hg,?_⟩
  intro f hf hp
  exact List.mem_cons.mp ((List.mem_append.mp hf).resolve_left (fun hm => ha _ hm hp))

theorem before_rest (hs : Shortest D.J x D.t (a ++ g::b))
    (last : Ends (a ++ g::b) y D.t) (hy : y ∈ A)
    (bad : Hard D A i h g) (hp : Fits D i h p) (av : Avoids p g)
    (hf : f=g ∨ f ∈ b) : Avoids p f := by
  rcases hf with rfl|hf
  · exact av
  obtain ⟨hs',ha,_⟩ := cut_shortest hs
  rw [show a++g::b=(a++[g])++b by simp] at last
  exact avoids_tail bad hp av hs' ha last hy hf

variable [DecidableEq V]

theorem Barrier.empty (bar : Barrier D j h g []) (lt : i<j)
    (bad : Hard D A i h f) : Saved D (insert g.1 A) i h f := by
  obtain ⟨p,⟨k,hk,s,hs,w,len⟩,av⟩ := bad.1
  obtain ⟨a,b,rfl,wa,_,_,last⟩ := bar.split lt w hk hs len
  have eq := bar.shortest.walk.nil_eq
  rw [eq] at wa last
  simp only [List.length_append] at len
  exact ⟨a,⟨k,hk,s,hs,wa,by omega⟩,(avoids_append.mp av).1,g.1,Finset.mem_insert_self ..,last⟩

theorem Barrier.lower (bar : Barrier D j h g q) (ear : Earlier D A h)
    (last : Ends (a++g::q) y D.t) (hy : y ∈ A) :
    ∃ z : V, ∀ i, i < j → ∀ f, Hard D A i h f → Saved D (insert z A) i h f := by
  by_cases empty : q=[]
  · subst q
    exact ⟨g.1,fun _ lt _ bad => bar.empty lt bad⟩
  have ne : g.2 ≠ D.t := by
    intro eq
    have hs := bar.shortest
    rw [eq] at hs
    exact empty hs.eq_nil
  rw [show a++g::q=(a++[g])++q by simp] at last
  have hl := suffix_last last empty
  let P (e : Arc V) := ∃ i, i < j ∧ Hard D A i h e
  have orient (i : Nat) (li : i < j) (f : Arc V) (bad : Hard D A i h f) :
      f ∈ q ∨ f.swap ∈ q := not_avoids.mp (bar.hard_on_tail li hl hy bad)
  by_cases hit : ∃ e ∈ q, P e
  · obtain ⟨l,e,r,eq,⟨i,li,bad⟩,rest⟩ := first_member P hit
    obtain ⟨p,hp,av⟩ := bad.1
    obtain ⟨z,hz⟩ := hp.last
    refine ⟨z,?_⟩
    have save (k : Nat) (lk : k<j) (f : Arc V) (hk : Hard D A k h f) (mem : f ∈ q) :
        Saved D (insert z A) k h f := by
      have he : e ∈ q := eq ▸ List.mem_append_right _ List.mem_cons_self
      have select := rest f mem ⟨k,lk,hk⟩
      have hs := bar.shortest
      rw [eq] at hs hl
      have af := before_rest hs hl hy bad hp av select
      exact bar.shared ear ne li lk bad he hk mem hp av af hz
    intro k lk f hk
    rcases orient k lk f hk with hm|hm
    · exact save k lk f hk hm
    · simpa using (save k lk _ hk.swap hm).swap
  refine ⟨y,?_⟩
  intro k lk f hk
  rcases orient k lk f hk with hm|hm
  · exact (hit ⟨f,hm,k,lk,hk⟩).elim
  · exact (hit ⟨_,hm,k,lk,hk.swap⟩).elim

end RestorableShortestPaths.Cutoff
