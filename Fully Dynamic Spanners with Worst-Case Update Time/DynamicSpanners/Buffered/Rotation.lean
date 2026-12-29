import DynamicSpanners.Buffered.Service
import DynamicSpanners.Phase

namespace DynamicSpanners.Buffered
open Finset Phase
variable {V : Type*} [LinearOrder V]

def toggle (g : Graph V) (e : V × V) := if e ∈ g then g.erase e else insert e g

def play (E : ℕ → V × V) : ℕ → Graph V
  | 0 => ∅
  | t+1 => toggle (play E t) (E t)

theorem plays (E : ℕ → V × V) : Updates E (play E) := by
  refine ⟨rfl,fun i => ?_⟩
  rw [play,toggle]
  split
  next yes => exact .inr (insert_erase yes).symm
  next => exact .inl rfl

structure Log (V : Type*) where
  seq : ℕ → V × V
  len : ℕ

def Log.now (s : Log V) := play s.seq s.len
def emptyLog (v : V) : Log V := ⟨fun _ => (v,v),0⟩
def push (s : Log V) (e : V × V) : Log V :=
  ⟨fun i => if i = s.len then e else s.seq i,s.len+1⟩

theorem push_prefix (s : Log V) (e : V × V) (i : ℕ) (h : i ≤ s.len) :
    play (push s e).seq i = play s.seq i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [play,play,ih (by omega)]
    simp [push,show i ≠ s.len by omega]

theorem push_now (s : Log V) (e : V × V) :
    (push s e).now = toggle s.now e := by
  change play (push s e).seq (s.len+1) = _
  rw [play,push_prefix _ _ _ le_rfl]
  simp [push,Log.now]

def send (s : Log V) (es : List (V × V)) := es.foldl push s

omit [LinearOrder V] in
theorem send_len (s : Log V) (es : List (V × V)) :
    (send s es).len = s.len + es.length := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (send (push s e) es).len = _
    rw [ih,List.length_cons]; simp [push]; omega

theorem send_now (s : Log V) (es : List (V × V)) (nd : es.Nodup) :
    (send s es).now = (s.now \ es.toFinset) ∪ (es.toFinset \ s.now) := by
  induction es generalizing s with
  | nil => simp [send]
  | cons e es ih =>
    change (send (push s e) es).now = _
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [ih _ nd,push_now,List.toFinset_cons,toggle]
    ext f
    simp only [mem_union,mem_sdiff,mem_insert,List.mem_toFinset]
    split <;> simp only [mem_erase,mem_insert] <;> grind

noncomputable def Log.goto (s : Log V) (g : Graph V) :=
  send s ((s.now \ g) ∪ (g \ s.now)).toList

theorem transfer (s : Log V) (g : Graph V) :
    (s.goto g).now = g ∧ (s.goto g).len = s.len + edits s.now g := by
  unfold Log.goto
  refine ⟨?_,?_⟩
  · rw [send_now _ _ (nodup_toList _),toList_toFinset]
    ext; simp only [mem_union,mem_sdiff]; tauto
  · rw [send_len,length_toList,card_union_of_disjoint,edits]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1

structure Pair (V : Type*) where
  old : Log V
  new : Log V
  age : ℕ

def Pair.graph (s : Pair V) := s.old.now ∪ s.new.now

def Safe (m : ℕ) (s : Pair V) := Disjoint s.old.now s.new.now ∧ s.age < m ∧
  s.old.now.card+s.age ≤ m ∧ s.old.len ≤ 2*m+2*s.age ∧ s.new.len ≤ 2*s.age

noncomputable def roll (m : ℕ) (v : V) (s : Pair V) (g : Graph V) : Pair V :=
  let r := s.old.goto (shrink s.old.now g)
  let l := s.new.goto (grow s.old.now g)
  if s.age+1 = m then ⟨l,emptyLog v,0⟩ else ⟨r,l,s.age+1⟩

theorem transition (m : ℕ) (v : V) (s : Pair V) (g : Graph V)
    (cap : g.card ≤ m) (h : Safe m s) (one : edits s.graph g ≤ 1) :
    let r := s.old.goto (shrink s.old.now g)
    let l := s.new.goto (grow s.old.now g)
    r.len ≤ s.old.len+2 ∧ l.len ≤ s.new.len+2 ∧ r.len ≤ 4*m ∧ l.len ≤ 2*m ∧
    (s.age+1 = m → r.now = ∅) ∧ (roll m v s g).graph = g ∧ Safe m (roll m v s g) := by
  intro r l
  obtain ⟨dis,age,rem,a,b⟩ := h
  obtain ⟨rn,rl⟩ := transfer s.old (shrink s.old.now g)
  obtain ⟨ln,ll⟩ := transfer s.new (grow s.old.now g)
  obtain ⟨left,right⟩ := step_cost _ _ g dis
  unfold Pair.graph at one
  have short : r.len ≤ s.old.len+2 := by unfold r; omega
  have small : l.len ≤ s.new.len+2 := by unfold l; omega
  have drop : r.now.card + (s.age+1) ≤ m := by
    unfold r; rw [rn]; have := drops_one s.old.now g; omega
  have exhausted (e : s.age+1 = m) : r.now = ∅ := card_eq_zero.mp (by omega)
  have split : Disjoint r.now l.now ∧ r.now ∪ l.now = g := by
    unfold r l; rw [rn,ln]; exact split_spec ..
  refine ⟨short,small,by omega,by omega,exhausted,?_⟩
  change (if s.age+1 = m then Pair.mk l (emptyLog v) 0 else Pair.mk r l (s.age+1)).graph = g ∧ _
  unfold roll
  split_ifs with e
  · have eq : l.now = g := by simpa [exhausted e] using split.2
    have empty : (emptyLog v).now = ∅ := rfl
    change l.now ∪ (emptyLog v).now = g ∧ Disjoint l.now (emptyLog v).now ∧ 0 < m ∧
      l.now.card+0 ≤ m ∧ l.len ≤ 2*m+2*0 ∧ 0 ≤ 2*0
    rw [eq,empty]
    exact ⟨by simp,by simp,by omega,by omega,by omega,by omega⟩
  · exact ⟨split.2,split.1,show s.age+1 < m by omega,drop,
      show r.len ≤ 2*m+2*(s.age+1) by omega,show l.len ≤ 2*(s.age+1) by omega⟩

end DynamicSpanners.Buffered
