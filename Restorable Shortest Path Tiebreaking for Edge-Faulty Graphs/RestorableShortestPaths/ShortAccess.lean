import RestorableShortestPaths.DualPartition
import RestorableShortestPaths.BoundedExcess

namespace RestorableShortestPaths.InternalFaults.Short
open Long
variable {V : Type*} {G : Graph V} {S : Finset V} {ρ : Family V} {π : Scheme V}
  {s t x y u v : V} {e f : Arc V} {a b p q r : Route V} {L : Nat} {w : Arc V → Int}

theorem active (sel : Tiebreaking G π) (he : e ∈ π s t) : Reach G s t := by
  by_contra h
  simp [sel.miss h] at he

theorem valid (sel : Tiebreaking G π) (he : e ∈ π s t) : Valid G [e] :=
  Valid.cons (by simp [Valid]) ((sel.hit (active sel he)).walk.mem_adj he)

theorem livePrefix (hp : Shortest G s t (a++e::b)) : Walk (G.delete e) s e.1 a := by
  obtain ⟨u,v⟩ := e
  obtain ⟨l,_,_,m,_⟩ := hp.slot
  exact l.walk.delete (l.walk.avoid_before l m le_rfl (by simp))

theorem approach (hp : Shortest G s t p) (he : e ∈ p) (hq : Shortest G x t q)
    (ha : ¬ Avoids q e) : ∃ r, Walk (G.delete e) e.1 x r ∧ r.length ≤ q.length := by
  obtain ⟨u,v⟩ := e
  rcases not_avoids.mp ha with hm|hm
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
    exact ⟨_,(livePrefix hq).reverse,by simp⟩
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨_,_,hv,_,hu⟩ := hp.slot
  obtain ⟨_,_,hu',_,hv'⟩ := hq.slot
  have l := hu.min _ hu'.walk
  have r := hv'.min _ hv.walk
  simp only [List.length_cons] at l r
  omega

/-- Non-long paths of length at least L² have a high baseline vertex
within L² hops of the end. Use the head of a deleted internal edge. -/
theorem access (hr : Tiebreaking (G.without [e]) (ρ [e])) (hj : Reach (G.without [e]) s t)
    (sh : ¬ LongTail G ρ S t s e L) (hl : L*L ≤ (ρ [e] s t).length) :
    ∃ x a b, ρ [e] s t = a++b ∧ Walk (G.without [e]) s x a ∧
      Walk (G.without [e]) x t b ∧ high G (ρ []) S t L x ∧ b.length ≤ L*L := by
  have hw := (hr.hit hj).walk
  have neg : ¬ ∀ d ∈ lastArcs (L*L) (ρ [e] s t), (common G (ρ []) S t L).adj d.1 d.2 :=
    fun ok => sh ⟨hl,ok⟩
  push Not at neg
  obtain ⟨⟨u,v⟩,hm,miss⟩ := neg
  let p := ρ [e] s t
  let l := p.take (p.length-L*L)
  let r := lastArcs (L*L) p
  have split : ρ [e] s t = l++r := (List.take_append_drop ..).symm
  obtain ⟨c,d,eq⟩ := List.mem_iff_append.mp hm
  change r=c++(u,v)::d at eq
  have bound : r.length ≤ L*L := lastArcs_length ..
  rw [eq] at split bound
  rw [split,←List.append_assoc] at hw
  obtain ⟨z,hz,hd⟩ := hw.split
  obtain ⟨rfl,hadj,wd⟩ := hd.uncons
  have highv : high G (ρ []) S t L v := by
    by_contra hn
    exact miss ⟨G.without_sub _ hadj,fun h => hn h.2⟩
  exact ⟨v,(l++c)++[(z,v)],d,by rw [split];simp,hz.append (.single hadj),wd,highv,
    by simp at bound;omega⟩

theorem one_cost (hL : 0<L) (gen : Generates G 1 w ρ) (res : Residual G ρ S t L s e f) :
    (ρ [e] s t).length ≤ (ρ [] s t).length+2*(L*L) := by
  have hπ : Generated G w (ρ []) := gen [] (by simp [Valid]) (by simp)
  have hr := gen [e] (valid hπ.scheme res.first) (by simp)
  have hj := active hr.scheme res.second
  have hs := (hπ.hit (active hπ.scheme res.first)).shortest
  by_cases hl : L*L ≤ (ρ [e] s t).length
  case neg => omega
  obtain ⟨z,a,b,eq,wa,wb,⟨⟨y,hy,hz⟩,far⟩,len⟩ :=
    access hr.scheme hj res.short hl
  have hw := wb.mono (G.without_sub [e])
  have ll := far b hw
  have yz : Reach G y t := by
    by_contra hn
    simp [hπ.miss hn,vertices] at hz
    subst z
    have := far [] (.nil _)
    simp at this
    omega
  obtain ⟨c,d,ecd,wc,wd⟩ := (hπ.hit yz).shortest.walk.cutVertex hz
  have opt := hπ.hit yz
  rw [ecd] at opt
  have od := opt.right wc wd
  have ob := hr.hit hj
  rw [eq] at ob
  have hhit : ¬ Avoids d e := by
    intro h
    have eb : b=d := (ob.right wa wb).eq (od.delete h)
    exact res.expensive (cheap_of_merge eq (by rw [eb];exact ecd) hy ll)
  obtain ⟨r,wr,lr⟩ := approach hs res.first od.shortest hhit
  have ld := od.shortest.min _ hw
  obtain ⟨l,u,eu⟩ := List.mem_iff_append.mp res.first
  rw [eu] at hs
  have walk : Walk (G.without [e]) s t (l++r++b) := ((livePrefix hs).append wr).append wb
  have bound := (hr.hit hj).shortest.min _ walk
  rw [eu]
  simp only [List.length_append,List.length_cons] at bound ⊢
  omega

end RestorableShortestPaths.InternalFaults.Short
