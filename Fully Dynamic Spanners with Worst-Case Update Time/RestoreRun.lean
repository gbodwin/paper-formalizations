import RestoreLocal
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

structure Core (V : Type*) where
  store : Bank V
  paid : Graph V

def advance (K d : ℕ) (m : Core V) (e : V × V) : Core V :=
  ⟨(edit K m.store e).1,settle d m.store.graph m.paid e⟩

def start (V : Type*) [LinearOrder V] : Core V := ⟨empty,∅⟩
def machine (K d : ℕ) (E : ℕ → V × V) : ℕ → Core V
  | 0 => start V
  | i+1 => advance K d (machine K d E i) (E i)

def graph (E : ℕ → V × V) : ℕ → Graph V
  | 0 => ∅
  | i+1 => flip (graph E i) (E i)

theorem store_ok {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (i : ℕ) :
    let w := (machine K d E i).store
    w.ok ∧ w.graph = graph E i := by
  induction i with
  | zero => exact ⟨init,rfl⟩
  | succ i ih =>
    have h := edit_ok kp ih.1 (E i)
    exact ⟨h.2.1,h.1.trans (congrArg (Link.flip · (E i)) ih.2)⟩

theorem paid_ok {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (i : ℕ)
    (g : ∀ j ≤ i, Single (graph E j)) :
    Paid d (graph E i) (machine K d E i).paid := by
  induction i with
  | zero =>
    refine ⟨⟨g 0 le_rfl,fun _ _ h => h,?_⟩,?_⟩
    · intro u; simp [machine,start,out]
    · intro u; simp [machine,start,graph,Due]
  | succ i ih =>
    have a := settle_ok (ih fun j b => g j (by omega)) (E i) (g (i+1) le_rfl)
    rw [machine,advance,(store_ok kp d E i).2,graph];exact a.1

abbrev Table (V : Type*) := V × V → Graph V

def refresh (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) (t : Table V) : Table V :=
  let D := dirty K w e
  let z := (edit K w e).1
  fun p => (t p \ D) ∪ D.filter fun f => p ∈ records K z S f

theorem refresh_ok {K : ℕ} (kp : 0<K) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    let z := (edit K w e).1
    refresh K w S e (bucket w.graph (panels K w) S) = bucket z.graph (panels K z) S := by
  intro z
  have good : z.ok := (edit_ok kp ok e).2.1
  funext p
  ext f
  by_cases m : f ∈ dirty K w e
  · simpa only [refresh,mem_union,mem_sdiff,mem_filter,m,not_true_eq_false,and_false,
      false_or,true_and] using (records_ok K good S f).2 p
  · simpa only [refresh,mem_union,mem_sdiff,mem_filter,m,not_false_eq_true,and_true,
      false_and,or_false] using unchanged kp ok S e f m p

def table (K d : ℕ) (E : ℕ → V × V) (S : Finset V) : ℕ → Table V
  | 0 => fun _ => ∅
  | i+1 => refresh K (machine K d E i).store S (E i) (table K d E S i)

theorem table_ok {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :
    let w := (machine K d E i).store
    table K d E S i = bucket w.graph (panels K w) S := by
  induction i with
  | zero => funext p;exact (Finset.eq_empty_of_forall_notMem fun e h => notMem_empty e (mem_filter.mp h).1).symm
  | succ i ih =>
    rw [table,ih]
    exact refresh_ok kp (store_ok kp d E i).1 S _

def answer (K d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :=
  let w := (machine K d E i).store
  spokes S (panels K w) ∪ (S ×ˢ S).biUnion fun p => pick (table K d E S i p)

theorem answer_eq {K : ℕ} (kp : 0<K) (d : ℕ) (E : ℕ → V × V) (S : Finset V) (i : ℕ) :
    let w := (machine K d E i).store
    answer K d E S i = emit w.graph (panels K w) S := by
  rw [answer,table_ok kp];rfl
end DynamicSpanners.Restore
