import EventDrive
namespace DynamicSpanners.Events
open Finset Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

structure Index (V : Type*) where
  spokes : Graph V
  buckets : Finset (Edge V × Edge V)
  residual : Graph V

def index (d : ℕ) (S : Finset V) (g : Graph V) : Index V :=
  ⟨stars g S,records g S g,B d g⟩

def keys (e : Edge V) (g : Graph V) (S : Finset V) :=
  ({e.1,e.2} : Finset V).biUnion fun x => (centers g S x).image (x, ·)

def patchAt (d : ℕ) (S : Finset V) (g : Graph V) (b : Bool) (e : Edge V)
    (a : Index V) : Index V :=
  let h := edit b e g
  let work := scan (larger b e g) e.1 e.2
  ⟨(a.spokes \ keys e g S) ∪ keys e h S,
   (a.buckets \ records g S work) ∪ records h S work,
   (a.residual \ stripe d e g) ∪ stripe d e h⟩

theorem keys_mem (e f : Edge V) (g : Graph V) (S : Finset V) :
    f ∈ keys e g S ↔ f.1 ∈ ({e.1,e.2} : Finset V) ∧ f ∈ stars g S := by
  obtain ⟨u,v⟩ := f
  simp [keys,stars]; grind

theorem patch_ok (d : ℕ) (S : Finset V) (g : Graph V) (b : Bool) (e : Edge V) :
    patchAt d S g b e (index d S g) = index d S (edit b e g) := by
  simp only [patchAt,index,Index.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · ext ⟨u,v⟩
    simp only [mem_union,mem_sdiff,keys_mem]
    by_cases h : u ∈ ({e.1,e.2} : Finset V)
    · simp [h]
    · have same : nbr (edit b e g) u = nbr g u := by
        rcases e with ⟨x,y⟩
        simp at h
        ext z
        cases b <;> simp [nbr,edit,h.1,h.2]
      simp [h,stars,centers,same]
  · ext ⟨p,f⟩
    simp only [mem_union,mem_sdiff,records_mem]
    have mem (h : Graph V) (w : f ∈ incoming h S p) := (mem_filter.mp w).1
    by_cases hx : f ∈ scan (larger b e g) e.1 e.2
    · simp only [hx,true_and]
      grind
    · have same : f ∈ incoming (edit b e g) S p ↔ f ∈ incoming g S p := by
        cases b
        · by_cases he : e ∈ g
          · have k : insert (e.1,e.2) (g.erase e) = g := insert_erase he
            have ht := outside_scan (G:=g.erase e) (u:=e.1) (v:=e.2) (p:=p) (e:=f) S
              (by rw [k]; exact hx)
            rw [k] at ht
            exact ht.symm
          · simp [edit,he]
        · exact outside_scan S hx
      have := mem g
      have := mem (edit b e g)
      grind
  · ext f
    simp only [mem_union,mem_sdiff,stripe_mem]
    by_cases h : f.1 ∈ ({e.1,e.2} : Finset V)
    · simp [h]
    · simp [h,off d e f b g h]

/-- Enumeration only specifies the graph denoted by the stored buckets. -/
def view (a : Index V) (S : Finset V) :=
  a.spokes ∪ (S ×ˢ univ).biUnion fun p =>
    pick ((a.buckets.filter fun x => x.1 = p).image Prod.snd)

theorem view_ok (d : ℕ) (S : Finset V) (g : Graph V) :
    view (index d S g) S = A3 g S := by
  have h (p : Edge V) :
      ((records g S g).filter fun x => x.1 = p).image Prod.snd = incoming g S p := by
    ext f
    constructor
    · intro m
      obtain ⟨⟨u,v⟩,a,rfl⟩ := mem_image.mp m
      obtain ⟨b,rfl⟩ := mem_filter.mp a
      exact (records_mem.mp b).2
    · intro m
      exact mem_image.mpr ⟨(p,f),mem_filter.mpr
        ⟨records_mem.mpr ⟨(mem_filter.mp m).1,m⟩,rfl⟩,rfl⟩
  simp only [view,index,h,A3,A]

/-- Five dictionary operations for each record replacement (two minimum queries,
a bucket edit and two output reference changes), two scans per endpoint arc. -/
def indexBill (d : ℕ) (S : Finset V) (g : Graph V) (b : Bool) (e : Edge V) :=
  let h := edit b e g
  let work := scan (larger b e g) e.1 e.2
  40 + 2*((keys e g S).card + (keys e h S).card) + 2*work.card +
    5*((records g S work).card + (records h S work).card) +
    4*((stripe d e g).card + (stripe d e h).card)

theorem index_cost (d : ℕ) (S : Finset V) (g : Graph V) (b : Bool) (e : Edge V) :
    indexBill d S g b e ≤ service d b e g := by
  have small (a : Graph V) : (keys e a S).card ≤ 2 := by
    have p : ({e.1,e.2} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
    exact (unionBound _ _ 1 (fun u _ => card_image_le.trans (centers_size a S u))).trans
      (by simpa using p)
  let work := scan (larger b e g) e.1 e.2
  have := records_size g S work
  have := records_size (edit b e g) S work
  have := small g
  have := small (edit b e g)
  unfold indexBill service
  dsimp only [work] at *
  omega
end DynamicSpanners.Events
