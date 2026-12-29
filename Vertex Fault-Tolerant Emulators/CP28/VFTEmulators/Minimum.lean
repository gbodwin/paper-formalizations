import VFTEmulators.OnlineRun

namespace VFTEmulators.Online.Min
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {c : Tape m d} {r : Job m} {x y : Node m}

def prefer : Job m → Finset (Node m)
  | brace | twig _ => {a}
  | spoke _ => {a,z}
  | test => {b}
  | _ => ∅

def trace (c : Tape m d) : Schedule.Trace (Job m) (Node m) := ⟨take c,prefer⟩

theorem smaller (r : Job m) : prefer r ⊆ faults r := by
  cases r <;> simp [prefer,faults]

theorem included (c : Tape m d) (r : Job m) :
    (plan m).bonus (record c) c r ⊆ (plan m).bonus (trace c) c r := by
  classical
  apply image_mono
  intro p h
  obtain ⟨u,⟨ne,l,k,o⟩,hit⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨u,⟨ne,fun x => l (smaller r x),fun x => k (smaller r x),o⟩,hit⟩

set_option maxHeartbeats 1200000 in
theorem extra {e : Sym2 (Node m)} (te : r ≠ test)
    (mem : e ∈ (plan m).bonus (trace c) c r) :
    e ∈ insert ((plan m).label r) (priorEdges c r) ∨ e ∈ (plan m).bonus (record c) c r := by
  classical
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp mem
  obtain ⟨_,⟨nx,free,free',⟨ax,mx⟩,⟨ay,my⟩⟩,hit⟩ := mem_filter.mp h
  change s((ends r).1,x) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at mx
  change s((ends r).2,y) ∈ insert s((ends r).1,(ends r).2) (priorEdges c r) at my
  rcases mem_insert.mp mx with eq|m0
  · have h : x = (ends r).2 := by rcases Sym2.eq_iff.mp eq with h|h <;> grind
    exact .inl (h.symm ▸ my)
  rcases mem_insert.mp my with eq|n
  · have h : y = (ends r).1 := by rcases Sym2.eq_iff.mp eq with h|h <;> grind
    exact .inl (by rw [h,show s(x,(ends r).1) = s((ends r).1,x) from Sym2.eq_swap]; exact mem_insert_of_mem m0)
  change x ∉ prefer r at free
  change y ∉ prefer r at free'
  by_cases br : r = bridge
  · subst r
    exact .inr (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,
      ⟨nx,by simp [record,faults],by simp [record,faults],
        ⟨ax,mem_insert_of_mem m0⟩,⟨ay,mem_insert_of_mem n⟩⟩,hit⟩,rfl⟩)
  by_cases b0 : r = brace
  · obtain ⟨j,_,lt,eq⟩ := prior_iff.mp n
    subst r
    cases j <;> simp [time,ends,prefer] at free' eq lt <;> grind
  obtain ⟨j,_,lt,eq⟩ := prior_iff.mp m0
  cases r <;> cases j <;> simp [time,ends,prefer] at free eq lt te br b0 <;> grind

theorem same (c : Tape m d) (r : Job m) :
    (plan m).emulator (trace c) c r = H c r := by
  apply Subset.antisymm
  · intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    obtain ⟨tk,lt⟩ := ((plan m).past_iff (record c)).mp hj
    have te : j ≠ test := by
      intro eq
      subst j
      cases r <;> simp [plan,time] at lt <;> omega
    rcases extra te h with g|g
    · exact mem_union_left _ ((plan m).sp_mono (record c) lt tk g)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,g⟩)
  · intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,included c j h⟩)

theorem psi_sub (c : Tape m d) (r : Job m) :
    (plan m).psi (record c) r ⊆ (plan m).psi (trace c) r := by
  classical
  intro p h
  obtain ⟨u,ne,l,k,o⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨u,ne,fun x => l (smaller r x),fun x => k (smaller r x),o⟩

theorem mass_le (c : Tape m d) (r : Job m) :
    (plan m).mass (record c) r ≤ (plan m).mass (trace c) r := by
  apply le_trans _ (sum_le_sum_of_subset (f := (plan m).counter (trace c) r) (psi_sub c r))
  apply sum_le_sum
  intro p _
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,psi_sub c j (mem_filter.mp hj).2⟩

end
end VFTEmulators.Online.Min
