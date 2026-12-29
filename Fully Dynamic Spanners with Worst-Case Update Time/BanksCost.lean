import BanksMaster
import BanksTransfer
namespace DynamicSpanners.Regroup.Link.Cycle
open Buffered Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def tally (B P : ℕ) (w : Replica V) : List (Instr V) → ℕ
  | [] => 0
  | z::zs => tickWork P w z + tally B P (tick B P w z) zs

theorem tally_last (B P : ℕ) (w : Replica V) (zs : List (Instr V)) (z : Instr V) :
    tally B P w (zs++[z]) = tally B P w zs + tickWork P (zs.foldl (tick B P) w) z := by
  induction zs generalizing w with
  | nil => simp [tally]
  | cons a l ih => simp only [List.cons_append,tally,ih,List.foldl_cons,Nat.add_assoc]

theorem packet_bound {K : ℕ} (hp : 0<K) (d x B P : ℕ) (E : ℕ → Edge V) (i : ℕ) (xs : List V) :
    tally B P (live K d x B P E xs (clock i)) (packet K d E i) ≤ 91*slotBudget P := by
  let l := packet K d E i
  let w := live K d x B P E xs (clock i)
  have len : l.length = 91 := length hp d E i
  have aux (j : ℕ) (h : j ≤ 91) : tally B P w (l.take j) ≤ j*slotBudget P := by
    induction j with
    | zero => simp [tally]
    | succ j ih =>
      have lt : j < l.length := by omega
      have e : wire K d E (clock i+j) = l[j] := by
        have a : (clock i + j)/91=i := by unfold clock;omega
        have r : (clock i + j)%91=j := by unfold clock;omega
        rw [wire,a,r,List.getElem?_eq_getElem lt];rfl
      have b := (slot_bound hp d x B P E xs (clock i+j)).2
      rw [e,live,partial_packet hp d E i j (by omega),List.foldl_append] at b
      rw [List.take_succ_eq_append_getElem lt,tally_last,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) b
  have b := aux 91 le_rfl
  rw [List.take_of_length_le len.le] at b
  exact b

structure Settings where
  K : ℕ
  d : ℕ
  x : ℕ
  B : ℕ
  P : ℕ

def bank (c : Settings) (us : List (List V)) (s : Log V) :=
  steps c.K c.d c.x c.B c.P s.seq us s.len

def action (c : Settings) (w : System V) (e : Edge V) :=
  update c.K c.d c.B c.P w e

def work (c : Settings) (w : System V) (e : Edge V) :=
  let zs := (dispatch c.K c.d w.master e).2
  masterWork c.K c.d w.master e +
    (w.fleet.map (fun v => 1 + tally c.B c.P v zs)).sum

def budget (c : Settings) (r : ℕ) := 139+r*(1+91*slotBudget c.P)

theorem push_eq (c : Settings) (us : List (List V)) (s : Log V) (e : Edge V) :
    action c (bank c us s) e = bank c us (Buffered.push s e) := by
  have same (i : ℕ) (h : i ≤ s.len) :
      steps c.K c.d c.x c.B c.P (Buffered.push s e).seq us i =
      steps c.K c.d c.x c.B c.P s.seq us i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [steps,steps,ih (by omega)]
      simp [Buffered.push,show j ≠ s.len by omega]
  unfold bank
  change _ = steps _ _ _ _ _ _ _ (s.len+1)
  rw [steps,same _ le_rfl]
  simp [action,Buffered.push]

omit [Fintype V] in
theorem graph_eq (E : ℕ → Edge V) (i : ℕ) : graph E i = play E i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [graph,play,ih];rfl

theorem bank_ok {c : Settings} (hp : 0<c.K) (us : List (List V)) (s : Log V) :
    let w := bank c us s
    w.master.1.graph = s.now ∧ w.fleet.length = us.length ∧
    (∀ v ∈ w.fleet, Valid v.machine) ∧
    ∀ e, work c w e ≤ budget c us.length := by
  intro w
  obtain ⟨a,b⟩ := system_eq c.d c.x c.B c.P s.seq hp us s.len
  change w.master = _ at a
  change w.fleet = _ at b
  refine ⟨?_,by rw [b,List.length_map],?_,?_⟩
  · rw [a,(history_ok hp c.d s.seq s.len).2,graph_eq];rfl
  · rw [b]
    intro v h
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp h
    exact (slot_bound hp c.d c.x c.B c.P s.seq xs _).1
  · intro e
    let t := Buffered.push s e
    have he : t.seq s.len = e := by simp [t,Buffered.push]
    have pre (i : ℕ) (h : i ≤ s.len) :
        steps c.K c.d c.x c.B c.P t.seq us i = steps c.K c.d c.x c.B c.P s.seq us i := by
      induction i with
      | zero => rfl
      | succ j ih =>
        rw [steps,steps,ih (by omega)]
        simp [t,Buffered.push,show j ≠ s.len by omega]
    have v := system_eq c.d c.x c.B c.P t.seq hp us s.len
    rw [pre _ le_rfl] at v
    have eq : w.master = _ := v.1
    have ew : w.fleet = _ := v.2
    unfold work budget
    dsimp only
    rw [eq,ew]
    apply Nat.add_le_add (master_bound hp (history_ok hp _ _ _).1 _)
    rw [← he,List.map_map]
    generalize us = ys
    induction ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
      exact Nat.add_le_add (Nat.add_le_add_left (packet_bound hp c.d c.x c.B c.P t.seq s.len x) 1) ih
end DynamicSpanners.Regroup.Link.Cycle
