import DynamicSpanners.Locality
namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def scan (H : Graph V) (u v : V) : Graph V :=
  ({u,v} : Finset V).biUnion fun x => (out H x).image (x, ·)

theorem scan_size {G : Graph V} {W : ℕ} (h : Degree G W) (u v : V) :
    (scan G u v).card ≤ 2*W := by
  have pair : ({u,v} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  exact (unionBound _ _ _ (fun i _ => card_image_le.trans (h i))).trans
    (Nat.mul_le_mul_right _ pair)

def records (G : Graph V) (S : Finset V) (work : Graph V) :=
  work.biUnion fun e => if e ∈ G then (centers G S e.1).image (fun i => ((i,e.2),e))
    else ∅

theorem records_size (G : Graph V) (S : Finset V) (work : Graph V) :
    (records G S work).card ≤ work.card := by
  conv => rhs; rw [← Nat.mul_one work.card]
  apply unionBound
  intro e _
  split
  · exact card_image_le.trans (centers_size ..)
  · simp

theorem records_mem {G work : Graph V} {S : Finset V} {p e : V × V} :
    (p,e) ∈ records G S work ↔ e ∈ work ∧ e ∈ incoming G S p := by
  constructor
  · intro h
    obtain ⟨f,hf,r⟩ := mem_biUnion.mp h
    split at r
    next yes =>
      obtain ⟨i,hi,eq⟩ := mem_image.mp r
      cases eq
      exact ⟨hf,mem_filter.mpr ⟨yes,hi,rfl⟩⟩
    next => simp at r
  · rintro ⟨w,r⟩
    obtain ⟨m,c,y⟩ := mem_filter.mp r
    refine mem_biUnion.mpr ⟨e,w,?_⟩
    rw [ite_eq_left m]
    exact mem_image.mpr ⟨p.1,c,by simp [y]⟩

/-- Every record outside the scanned outgoing arcs is unchanged, including all
old arcs entering a changed head from another vertex. -/
theorem outside_scan {G : Graph V} {u v : V} {p e : V × V} (S : Finset V)
    (off : e ∉ scan (insert (u,v) G) u v) :
    e ∈ incoming (insert (u,v) G) S p ↔ e ∈ incoming G S p := by
  by_cases m : e ∈ insert (u,v) G
  · have no : e.1 ∉ ({u,v} : Finset V) := by
      intro a
      exact off (mem_biUnion.mpr ⟨e.1,a,mem_image.mpr ⟨e.2,mem_filter.mpr
        ⟨mem_univ _,m⟩,rfl⟩⟩)
    have old : e ∈ G := (mem_insert.mp m).resolve_left (by rintro rfl; simp at no)
    simp only [incoming,mem_filter,centers_stable G S no,m,old]
  · have old : e ∉ G := fun h => m (mem_insert_of_mem h)
    simp [incoming,m,old]

/-- Remove every old record at the scanned arcs and insert the new ones. -/
theorem record_patch (G : Graph V) (S : Finset V) (u v : V) :
    let H := insert (u,v) G
    let work := scan H u v
    (records G S G \ records G S work) ∪ records H S work = records H S H := by
  dsimp only
  ext ⟨p,e⟩
  simp only [mem_union,mem_sdiff,records_mem]
  by_cases h : e ∈ scan (insert (u,v) G) u v
  · simp only [h, true_and, incoming, mem_filter]
    grind
  · rw [outside_scan S h]
    simp only [h, false_and, incoming, mem_filter, mem_insert]
    grind

theorem record_cost {G : Graph V} {u v : V} {W : ℕ} (S : Finset V)
    (h : Degree (insert (u,v) G) W) :
    let H := insert (u,v) G
    let work := scan H u v
    (records G S work).card + (records H S work).card ≤ 4*W := by
  have a := scan_size h u v
  exact (Nat.add_le_add ((records_size ..).trans a) ((records_size ..).trans a)).trans
    (by rw [← Nat.add_mul])

end DynamicSpanners
