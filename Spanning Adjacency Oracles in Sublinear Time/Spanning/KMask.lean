import Spanning.KRead
import Spanning.First

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine State Finset
variable {n m b : ℕ} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
  {I : Input n} {a : Live (Vertex n)} {M : Machine n} {s : State (Vertex n)}

def remaining (G : Graph (Vertex n)) (ss : List (State (Vertex n))) :=
  G \ Spanning.answers G ss

def keep (ds : List (RAM.Local n)) (a : Live (Vertex n)) (b : ℕ) (e : Edge n) :=
  let q := ask e.1 e.2 ds
  CPU.Task.mk (hit (Memory.view a) b e && !q.val) (q.steps + 16)

theorem keep_cost (ds : List (RAM.Local n)) (a : Live (Vertex n)) (b : ℕ) (e : Edge n) :
    (keep ds a b e).steps = ds.length*(10*Nat.clog 2 n+13)+17 := by
  simp only [keep,ask_cost]

theorem keep_iff (h : Linked n ds ss) (modl : Models a M.store)
    (v : Machine.Valid M I s b) {e : Edge n} (legal : e ∈ I.graph) :
    (keep ds a b e).val = true ↔ e ∈ successes (remaining I.graph ss) s b := by
  have eq : hit (Memory.view a) b e = true ↔ e ∈ successes I.graph s b := by
    simpa only [hit,Memory.view,useful,modl.1,(modl.2.1 _).2.2] using v.data.test legal
  simp only [keep,Bool.and_eq_true,eq,h.ask_eq,canonical I.simple legal,remaining,
    successes,mem_filter,mem_sdiff,mem_answers,Bool.not_eq_true',Bool.eq_false_iff,
    Ne,List.any_eq_true]
  exact ⟨fun ⟨good,no⟩ => ⟨⟨legal,fun t => no t.2⟩,good.2⟩,
    fun ⟨present,good⟩ => ⟨⟨legal,good⟩,fun t => present.2 ⟨legal,t⟩⟩⟩

def select (ds : List (RAM.Local n)) (a : Live (Vertex n)) (b : ℕ) (w : Fin m → Edge n) :=
  (inspect (fun i => (keep ds a b (w i)).val) m).map w

theorem select_eq (h : Linked n ds ss) (modl : Models a M.store)
    (v : Machine.Valid M I s b) (w : Fin m → Edge n) (legal : ∀ i, w i ∈ I.graph) :
    select ds a b w = first (successes (remaining I.graph ss) s b) w := by
  let ok := fun i => (keep ds a b (w i)).val
  let ids := univ.filter (fun i => w i ∈ successes (remaining I.graph ss) s b)
  have mem : ∀ i, i ∈ ids ↔ ok i = true := by
    intro i
    simp only [ids,mem_filter,mem_univ,true_and,ok,keep_iff h modl v (legal i)]
  have spec := inspect_spec ok m le_rfl
  change (inspect ok m).map w = if h : ids.Nonempty then some (w (ids.min' h)) else none
  cases eq : inspect ok m with
  | none =>
    rw [eq,FirstSpec] at spec
    have empty : ¬ids.Nonempty := fun ⟨i,hi⟩ => spec i i.isLt ((mem i).mp hi)
    simp [empty]
  | some i =>
    rw [eq,FirstSpec] at spec
    have mi := (mem i).mpr spec.2.1
    have live : ids.Nonempty := ⟨i,mi⟩
    have q : i = ids.min' live := le_antisymm
      (spec.2.2 _ (ids.min' live).isLt ((mem _).mp (min'_mem _ live))) (min'_le _ _ mi)
    simp [live,q]

end Spanning.CertRead
