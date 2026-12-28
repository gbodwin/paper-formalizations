import RestorableShortestPaths.ShortComparison

namespace RestorableShortestPaths.InternalFaults.Short
variable {V : Type*} {G : Graph V} {S : Finset V} {ρ : Family V}
  {s t x y u v : V} {e f d : Arc V} {a b p q r F : Route V} {L : Nat}
  {w : Arc V → Int} {π : Scheme V} {B : V → Prop}

/-- Use a single trimmed graph for every pair of failures. The choice
of a final leg retains the actual joining point and prefix. -/
theorem leg (hg : Generated (trimmed G B) w π) (hi : inside B F) (hs : B s)
    (hp : Shortest (G.without F) s t p) (ne : s ≠ t) :
    ∃ x a b z, B x ∧ Walk (G.without F) s x a ∧ Walk (G.without F) x t b ∧
      Shortest (G.without F) s t (a++b) ∧ Ends b z t ∧
      ((x=z ∧ b=[(x,t)]) ∨ Opt (trimmed G B) w x t b) := by
  obtain ⟨z,last⟩ := Cutoff.final_arc hp.walk (fun eq => ne (Walk.nil_eq
    (eq ▸ hp.walk : Walk (G.without F) s t [])))
  by_cases hz : B z
  · obtain ⟨a,rfl⟩ := last
    obtain ⟨u,wa,wb⟩ := hp.walk.split
    obtain ⟨rfl,_⟩ := wb.uncons
    exact ⟨_,a,_,_,hz,wa,wb,hp,⟨[],rfl⟩,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨x,a,b,rfl,wa,wb,hx,wt,hb⟩ := Cutoff.exit (G.without_sub F) hs hz hp.walk last
  have ob := hg.hit wt.reach
  have wr := ob.shortest.walk.mono (sub hi)
  have hne : π x t ≠ [] := by
    intro he
    obtain rfl := Walk.nil_eq (he ▸ wr : Walk (G.without F) x t [])
    have eq := (hp.right wa wb).eq_nil
    have hm := hb.mem
    simp [eq] at hm
  obtain ⟨y,hy⟩ := Cutoff.final_arc wr hne
  refine ⟨x,a,_,y,hx,wa,wr,⟨wa.append wr,?_⟩,hy,.inr ob⟩
  intro r hr
  apply le_trans _ (hp.min _ hr)
  simp only [List.length_append]
  exact Nat.add_le_add_left (ob.shortest.min _ wt) _

def region (ρ : Family V) (S : Finset V) (t x : V) : Prop :=
  baseline (ρ []) S t x ∨ ∃ y ∈ S, ∃ d ∈ ρ [] y t, x ∈ vertices t (ρ [d] y t)

theorem region_inside (gen : Generates G 1 w ρ) (res : Residual G ρ S t L s e f) :
    inside (region ρ S t) [e,f] := by
  have sel : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  have he := inside_one sel res.source res.first _ List.mem_cons_self
  have hf := endpoints (gen.rpts [e] (valid sel res.first) (by simp)) res.second
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact ⟨.inl he.1,.inl he.2⟩
  · exact ⟨.inr ⟨_,res.source,_,res.first,hf.1⟩,.inr ⟨_,res.source,_,res.first,hf.2⟩⟩

variable [Fintype V] [DecidableEq V]

def Charged (G : Graph V) (ρ : Family V) (S : Finset V) (t : V) (L : Nat)
    (w : Arc V → Int) (z : V) :=
  let U := near (ρ []) S t L
  let D := fiber (trimmed G (region ρ S t)) w t z
  z ∈ U ∨ (D ∩ U).Nonempty ∨ L ≤ D.card

theorem charge_or_compare {g : Arc V → Int} (hL : 0<L) (gen : Generates G 1 w ρ)
    (res : Residual G ρ S t L s e f) (hx : region ρ S t x)
    (wa : Walk (G.without [e,f]) s x a) (wb : Walk (G.without [e,f]) x t b)
    (hp : Shortest (G.without [e,f]) s t (a++b)) (last : Ends b y t)
    (kind : (x=y ∧ b=[(x,t)]) ∨ Opt (trimmed G (region ρ S t)) g x t b) :
    Charged G ρ S t L g y ∨ (a++b).length ≤ (ρ [] s t).length+2*(L*L)+2*L ∨
      ∃ r z, Shortest (G.without [e,f]) s t r ∧ Ends r z t ∧ z ∈ preds G ρ 1 S t := by
  have sel : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  have ne : x ≠ t := by
    intro eq
    subst x
    have hm := last.mem
    simp [(hp.right wa wb).eq_nil] at hm
  by_cases len : b.length ≤ L
  case neg =>
    rcases kind with ⟨_,rfl⟩|opt
    · simp at len;omega
    exact .inl (.inr (.inr ((le_of_not_ge len).trans (length_le_fiber opt last))))
  by_cases hbase : baseline (ρ []) S t x
  · have nearX := near_mem sel hbase ne (wb.mono (G.without_sub [e,f])) len
    left
    rcases kind with ⟨rfl,_⟩|opt
    · exact .inl nearX
    exact .inr (.inl ⟨x,Finset.mem_inter.mpr ⟨mem_fiber.mpr ⟨b,opt,last⟩,nearX⟩⟩)
  obtain ⟨z,hz,d,hd,hm⟩ := (show baseline (ρ []) S t x ∨ _ from hx).resolve_left hbase
  right
  apply cross_bound hL gen res hp wa wb ne len hz hd hm
  have insideD := inside_one sel hz hd
  rcases kind with ⟨_,rfl⟩|opt
  · have w : Walk (trimmed G (baseline (ρ []) S t)) x t [(x,t)] :=
      wb.transfer (fun a ha => by
        obtain rfl := List.mem_singleton.mp ha
        exact ⟨G.without_sub _ (wb.mem_adj ha),fun hb => hbase hb.1⟩)
    exact (w.mono (sub insideD)).of_delete.2
  · have hsub : Subgraph (trimmed G (region ρ S t)) (trimmed G (baseline (ρ []) S t)) :=
      fun h => ⟨h.1,fun hb => h.2 ⟨.inl hb.1,.inl hb.2⟩⟩
    exact ((opt.shortest.walk.mono hsub).mono (sub insideD)).of_delete.2

end RestorableShortestPaths.InternalFaults.Short
