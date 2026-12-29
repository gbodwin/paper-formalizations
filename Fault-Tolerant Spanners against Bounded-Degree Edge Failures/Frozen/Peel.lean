prelude
import Calls

namespace MinDegree
open JointCover Host
variable {V E : Type} [DecidableEq V] {phys : E → V × V}
  {G : List E} {vs : List V} {T fuel : Nat}

structure Result (V E : Type) where
  removed : List E
  remaining : List E
  vertices : List V

def star (phys : E → V × V) (v : V) (e : E) :=
  decide ((phys e).1 = v ∨ (phys e).2 = v)

def run (phys : E → V × V) (T : Nat) : Nat → List V → List E → Result V E
  | 0,vs,G => ⟨[],G,vs⟩
  | i+1,vs,G =>
    match vs.find? (fun v => decide (load phys G v ≤ T)) with
    | none => ⟨[],G,vs⟩
    | some v =>
      let p := run phys T i (vs.erase v) (G.filter fun e => !star phys v e)
      ⟨G.filter (star phys v) ++ p.removed,p.remaining,p.vertices⟩

def onList (phys : E → V × V) (vs : List V) (G : List E) :=
  ∀ e ∈ G, (phys e).1 ∈ vs ∧ (phys e).2 ∈ vs

structure Good (phys : E → V × V) (vs : List V) (G : List E) (T : Nat)
    (p : Result V E) : Prop where
  split : Split G p.removed p.remaining
  edges : p.remaining.Sublist G
  live : p.vertices.Sublist vs
  support : onList phys p.vertices p.remaining
  high : ∀ v ∈ p.vertices, T < load phys p.remaining v
  bill : p.removed.length ≤ vs.length*T

theorem charge (phys : E → V × V) (v : V) (G : List E) :
    (G.filter (star phys v)).length = load phys G v := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    rw [List.filter_cons]
    change _ = incident phys v e + load phys G v
    by_cases h : (phys e).1 = v ∨ (phys e).2 = v <;> simp [star,incident,h,ih,Nat.add_comm]

theorem done (h : onList phys vs G) (hh : ∀ v ∈ vs, T < load phys G v) :
    Good phys vs G T ⟨[],G,vs⟩ :=
  ⟨fun _ => Iff.rfl,List.Sublist.refl _,List.Sublist.refl _,h,hh,Nat.zero_le _⟩

theorem correct (h : onList phys vs G) (hf : vs.length ≤ fuel) :
    Good phys vs G T (run phys T fuel vs G) := by
  induction fuel generalizing vs G with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (by omega : vs.length = 0)
    exact done h (by simp [he])
  | succ i ih =>
    rw [run]
    split
    next hn =>
      exact done h (by simpa using List.find?_eq_none.mp hn)
    next v hv =>
      have hm := List.mem_of_find?_eq_some hv
      have hlo : load phys G v ≤ T := by simpa using List.find?_some hv
      have hlen := List.length_erase_of_mem hm
      have hp := List.length_pos_of_mem hm
      have h' : onList phys (vs.erase v) (G.filter fun e => !star phys v e) := by
        intro e he
        obtain ⟨he,hv'⟩ := List.mem_filter.mp he
        have hn : ¬ ((phys e).1 = v ∨ (phys e).2 = v) := by simpa [star] using hv'
        exact ⟨(List.mem_erase_of_ne (fun h' => hn (.inl h'))).mpr (h e he).1,
          (List.mem_erase_of_ne (fun h' => hn (.inr h'))).mpr (h e he).2⟩
      have r := ih h' (by omega)
      refine ⟨?_,r.edges.trans List.filter_sublist,r.live.trans List.erase_sublist,
        r.support,r.high,?_⟩
      · intro e
        simp only [List.append_assoc,List.mem_append (a := e) (s := G.filter (star phys v)),
          ← r.split e,List.mem_filter]
        cases star phys v e <;> simp
      · have hle := Nat.le_trans (Nat.le_of_eq (charge phys v G)) hlo
        have he : vs.length*T = T+(vs.erase v).length*T := by
          have hnew := congrArg (fun i => i*T) (show vs.length = 1+(vs.erase v).length by omega)
          simpa [Nat.add_mul] using hnew
        simp only [List.length_append,he]
        exact Nat.add_le_add hle r.bill

theorem lemma_4_4 (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs) (T : Nat) :
    Good phys vs G T (run phys T vs.length vs G) :=
  correct (fun _ _ => ⟨hv _,hv _⟩) (Nat.le_refl _)

theorem Good.leaf {p : Result V E} (r : Good phys vs G T p)
    (hT : 1 ≤ T) {v : V} {e : E} (mem : e ∈ G) (hv : star phys v e)
    (only : ∀ a ∈ G, star phys v a → a = e) (nd : G.Nodup) :
    e ∉ p.remaining ∧ e ∈ p.removed := by
  have no : e ∉ p.remaining := by
    intro he
    have hl : v ∈ p.vertices := by
      obtain ⟨hl,hr⟩ := r.support e he
      rcases of_decide_eq_true hv with h|h
      · exact h ▸ hl
      · exact h ▸ hr
    have sub : p.remaining.filter (star phys v) ⊆ [e] := by
      intro a ha
      obtain ⟨ha,hv⟩ := List.mem_filter.mp ha
      exact List.mem_singleton.mpr (only a (r.edges.subset ha) hv)
    have hn : (p.remaining.filter (star phys v)).Nodup := (r.edges.nodup nd).filter _
    have hh := hn.length_le_of_subset sub
    rw [charge] at hh
    exact Nat.not_le_of_lt (r.high v hl) (Nat.le_trans hh hT)
  exact ⟨no,(List.mem_append.mp ((r.split e).mp mem)).resolve_right no⟩
end MinDegree
