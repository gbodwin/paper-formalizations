import AlignThree
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def post (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) :=
  if e ∈ w.graph then (lamps K w S e.1 e.2) ×ˢ ({e.2} : Finset V) else ∅

theorem post_ok (K : ℕ) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    (post K w S e).card ≤ 2 ∧ ∀ p, p ∈ post K w S e ↔ e ∈ heads w.graph (panels K w) S p := by
  have b : (lamps K w S e.1 e.2).card ≤ 2 := by
    unfold lamps
    split
    · apply (card_union_le ..).trans
      simp only [lamp,first_size];omega
    · simp
  unfold post
  split
  next h =>
    refine ⟨by simpa using b,?_⟩
    simp only [mem_product,mem_singleton,lamps_eq K ok,heads,mem_filter,h,true_and]
    intro p;rw [eq_comm]
  next h => simp [heads,h]

theorem still {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e f : V × V)
    (no : f ∉ dirty K w e) (p : V × V) :
    f ∈ heads w.graph (panels K w) S p ↔
    f ∈ heads (edit K w e).1.graph (panels K (edit K w e).1) S p := by
  simp only [dirty,mem_insert,mem_union,not_or] at no
  rw [heads,heads,mem_filter,mem_filter,(edit_ok kp ok e).1,flip_mem,
    quiet kp ok S e f.1 f.2 p.1 no.2.1]
  simp [no.1]

def patch3 (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) (t : Table V) : Table V :=
  let D := dirty K w e
  let z := (edit K w e).1
  fun p => (t p \ D) ∪ D.filter fun f => p ∈ post K z S f

theorem patch3_ok {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    let z := (edit K w e).1
    patch3 K w S e (heads w.graph (panels K w) S) = heads z.graph (panels K z) S := by
  intro z
  have good : z.ok := (edit_ok kp ok e).2.1
  funext p
  ext f
  by_cases m : f ∈ dirty K w e
  · simpa only [patch3,mem_union,mem_sdiff,mem_filter,m,not_true_eq_false,and_false,
      false_or,true_and] using (post_ok K good S f).2 p
  · simpa only [patch3,mem_union,mem_sdiff,mem_filter,m,not_false_eq_true,and_true,
      false_and,or_false] using still kp ok S e f m p

def index3 (K d : ℕ) (E : ℕ → V × V) (S : Finset V) : ℕ → Table V
  | 0 => fun _ => ∅
  | i+1 => patch3 K (machine K d E i).store S (E i) (index3 K d E S i)

theorem index3_ok {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :
    let w := (machine K d E i).store
    index3 K d E S i = heads w.graph (panels K w) S := by
  induction i with
  | zero => funext p;exact (Finset.eq_empty_of_forall_notMem fun e h => notMem_empty e (mem_filter.mp h).1).symm
  | succ i ih =>
    rw [index3,ih]
    exact patch3_ok kp (store_ok kp d E i).1 S _

def reply (K d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :=
  let w := (machine K d E i).store
  spokes S (panels K w) ∪ (S ×ˢ univ).biUnion fun p => pick (index3 K d E S i p)

theorem reply_eq {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :
    let w := (machine K d E i).store
    reply K d E S i = image3 w.graph (panels K w) S := by
  rw [reply,index3_ok kp];rfl
end DynamicSpanners.Align
