import RestorableShortestPaths.CutoffGraph
import RestorableShortestPaths.CoreCycles

namespace RestorableShortestPaths.Cutoff
open InternalFaults
variable {V : Type*} {G : Graph V} {s t x y : V} {e f : Arc V}
  {p q a b : Route V} {h : Nat} {A : Finset V}

theorem choice (hp : Shortest G s t p) (eq : p=a++e::b) (last : Ends p y t)
    (hf : ¬ (f.1 ∈ vertices t p ∧ f.2 ∈ vertices t p))
    (hq : Shortest (G.without [e,f]) s t q) (he : Ends q x t) :
    (∃ r, Walk (G.without [e,f]) s t r ∧ r.length ≤ q.length ∧ Ends r y t) ∨
      Possible (onPath G s t p) a.length q.length f := by
  have subG : Subgraph (G.without [e,f]) G := G.without_sub [e,f]
  by_cases hx : x ∈ vertices t p
  · obtain ⟨l,r,hl,wl,wr⟩ := hp.walk.cutVertex hx
    rw [hl] at hp last
    have hr := (hp.right wl wr).adjacent (subG (hq.walk.mem_adj he.mem))
    rw [hr] at last
    have eqxy : x=y := Ends.unique ⟨l,rfl⟩ last
    subst x
    exact .inl ⟨q,hq.walk,le_rfl,he⟩
  obtain ⟨z,l,r,eqr,wl,wr,hz,wtrim,lst⟩ := exit subG hp.walk.start_mem hx hq.walk he
  have ne : r ≠ [] := by obtain ⟨d,hd⟩ := lst; simp [hd]
  rw [eqr] at hq ⊢
  have zne : z ≠ t := by
    intro h
    subst z
    exact ne (hq.right wl wr).eq_nil
  obtain ⟨c,d,hcd,wc,wd⟩ := hp.walk.cutVertex hz
  have hh := hp
  rw [hcd] at hh
  by_cases le : c.length ≤ a.length
  · have lb := (hh.left wc wd).min _ (wl.mono subG)
    exact .inr ⟨r,⟨c.length,le,z,⟨zne,c,d,hcd,wc,wd,rfl⟩,wtrim,
      by simp;omega⟩,wr.of_delete.1.of_delete.2⟩
  have len : d.length ≤ b.length := by
    have := congrArg List.length (hcd.symm.trans eq)
    simp only [List.length_append,List.length_cons] at this
    omega
  have ha := outside hp.walk hf
  rw [hcd,avoids_append] at ha
  rw [eq] at hp
  have live : Walk (G.without [e,f]) z t d :=
    (wd.delete ha.2).delete (after_cutoff hp wd len)
  have bound := (hh.right wc wd).min _ (wr.mono subG)
  have nd : d ≠ [] := fun heq => zne (Walk.nil_eq (heq ▸ wd : Walk G z t []))
  rw [hcd] at last
  exact .inl ⟨l++d,wl.append live,by simp;omega,append_last _ (suffix_last last nd)⟩

theorem bounded [DecidableEq V] (hp : Shortest G s t p) (b : Nat) :
    ∃ A : Finset V, A.card ≤ 3*(b+1)+1 ∧ (∀ x ∈ A, G.adj x t) ∧
      ∀ e ∈ p, ∀ f : Arc V, ¬ (f.1 ∈ vertices t p ∧ f.2 ∈ vertices t p) →
      ∀ q, Shortest (G.without [e,f]) s t q → q.length ≤ p.length+b →
      ∃ r x, Shortest (G.without [e,f]) s t r ∧ Ends r x t ∧ x ∈ A := by
  classical
  by_cases empty : p=[]
  · exact ⟨∅,by simp,by simp,by simp [empty]⟩
  obtain ⟨y,last⟩ := final_arc hp.walk empty
  obtain ⟨A,ha,cover⟩ := interval (onPath G s t p) p.length
    (fun _ _ _ => lower_on hp) (b+1)
  let B := (insert y A).filter (fun x => G.adj x t)
  refine ⟨B,Finset.card_filter_le .. |>.trans
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right ha 1)),
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro e he f hf q hq len
  obtain ⟨l,u,eq⟩ := List.mem_iff_append.mp he
  have nq : q ≠ [] := by
    intro h
    have eqst := Walk.nil_eq (h ▸ hq.walk : Walk (G.without [e,f]) s t [])
    subst s
    exact empty hp.eq_nil
  obtain ⟨x,hx⟩ := final_arc hq.walk nq
  suffices sol : ∃ r, Walk (G.without [e,f]) s t r ∧ r.length ≤ q.length ∧
      ∃ z ∈ insert y A, Ends r z t by
    obtain ⟨r,w,lr,z,hz,lz⟩ := sol
    exact ⟨r,z,⟨w,fun _ hw => lr.trans (hq.min _ hw)⟩,lz,
      Finset.mem_filter.mpr ⟨hz,G.without_sub _ (w.mem_adj lz.mem)⟩⟩
  rcases choice hp eq last hf hq hx with ⟨r,w,lr,hr⟩|poss
  · exact ⟨r,w,lr,y,Finset.mem_insert_self ..,hr⟩
  obtain ⟨r,w,lr,z,hz,lz⟩ := realize hp eq hf (cover _ _ _ (by omega) poss)
  exact ⟨r,w,lr,z,Finset.mem_insert_of_mem hz,lz⟩

end RestorableShortestPaths.Cutoff
