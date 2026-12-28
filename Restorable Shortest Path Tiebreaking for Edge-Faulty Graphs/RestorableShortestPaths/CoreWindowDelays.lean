import RestorableShortestPaths.CoreWindowCorrect

/-!
# Private ownership and forwarding of the delays

The delay for (s,(u,v)) belongs to u. For a known tree arc u→v, processor
v knows the reverse key's delay locally and obtains the forward delay
from u. Both words then travel with the arc in the ancestor protocol.
The two labels need no globally shared random seed.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n q m bits t H L B d : Nat} {s x y : Fin n} {e : Arc (Fin n)}
  {A : State n} {net : Inputs n} {S : Finset (Fin n)} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}

structure Mark (n q : Nat) where
  edge : Arc (Fin n)
  forward : Fin q
  backward : Fin q
  deriving DecidableEq

def privateWord (a : Shift (addresses₁ n) q) (u v s : Fin n) :=
  a (id₁ n (s,(u,v)))

def annotate (a : Shift (addresses₁ n) q) (s : Fin n) (e : Arc (Fin n)) : Mark n q :=
  ⟨e,privateWord a e.1 e.2 s,privateWord a e.2 e.1 s⟩

def marked (A : State n) (a : Shift (addresses₁ n) q) (s : Fin n) :
    Nat → Fin n → Option (Mark n q)
  | 0,x => ((basePlan (row A s)).parent x).map fun y =>
      ⟨(y,x),privateWord a y x s,privateWord a x y s⟩
  | j+1,x => ((basePlan (row A s)).parent x).bind fun y => marked A a s j y

theorem marked_eq (A : State n) (a : Shift (addresses₁ n) q) (s x : Fin n) (j : Nat) :
    marked A a s j x = ((basePlan (row A s)).send j x).map (annotate a s) := by
  induction j generalizing x with
  | zero =>
    rw [marked,Plan.send]
    cases (basePlan (row A s)).parent x <;> rfl
  | succ j ih =>
    rw [marked,Plan.send]
    cases (basePlan (row A s)).parent x with
    | none => rfl
    | some y => exact ih y

def inbox (A : State n) (a : Shift (addresses₁ n) q) (s x : Fin n) (H : Nat) :=
  (List.range H).filterMap (fun j => marked A a s j x)

def seek (e : Arc (Fin n)) : List (Mark n q) → Option (Fin q)
  | [] => none
  | a::l => if e = a.edge then some a.forward
      else if e = a.edge.swap then some a.backward else seek e l

theorem seek_ok (a : Shift (addresses₁ n) q) (s : Fin n) (p : Route (Fin n))
    (he : e ∈ p ∨ e.swap ∈ p) :
    seek e (p.map (annotate a s)) = some (a (id₁ n (s,e))) := by
  induction p with
  | nil => simp at he
  | cons b p ih =>
    rw [List.map_cons,seek]
    change (if e = b then some (a (id₁ n (s,b))) else
      if e = b.swap then some (a (id₁ n (s,b.swap))) else _) = _
    by_cases hh : e = b
    · rw [ite_eq_left hh,hh]
    rw [ite_eq_right hh]
    by_cases hh' : e = b.swap
    · rw [ite_eq_left hh',hh']
    rw [ite_eq_right hh']
    apply ih
    simp only [List.mem_cons] at he
    have hn : e.swap ≠ b := fun he => hh' (by rw [← he,Prod.swap_swap])
    tauto

theorem inbox_eq (A : State n) (a : Shift (addresses₁ n) q) (s x : Fin n) (H : Nat) :
    inbox A a s x H = ((basePlan (row A s)).collect H x).reverse.map (annotate a s) := by
  simp only [inbox,Plan.collect,List.reverse_reverse,List.map_filterMap,marked_eq]

theorem ExactRows.local_delay (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (a : Shift (addresses₁ n) q)
    (hp : id₁ n (s,e) ∈ participants (singles A net bits L B) x) :
    seek e (inbox A a s x (width L B)) = some (a (id₁ n (s,e))) := by
  obtain ⟨hs,hh⟩ := h.participant hg hp
  have hw := ((h.base hs).accurate hg e L B)
  obtain ⟨_,hd⟩ := Option.isSome_iff_exists.mp (mem_present.mp hp)
  rw [singles_id] at hd
  have ha := offset_active hd
  have hx := List.all_eq_true.mp ha _ (one e).first_mem
  obtain ⟨_,hy⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_,hv,_⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨hj,_⟩ := hw.sound (one e).first_mem hv
  rw [inbox_eq,((h.base hs).ok.agrees hg _).collect hj]
  apply seek_ok
  simpa using not_avoids.mp (window_iff.mp hh)

theorem ExactRows.base_port (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hy : (basePlan (row A s)).parent x = some y) :
    s ∈ S ∧ G.adj y x ∧ Reach G s y := by
  obtain ⟨_,hb,_⟩ := Option.bind_eq_some_iff.mp hy
  have hs := h.source hb
  have hx := (h.base hs).valid hb
  have he := ((h.base hs).ok.agrees hg 1).port hx hy
  exact ⟨hs,he,(edge_length hg hx (G.symm he)).1⟩

theorem ExactRows.mark_count (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (a : Shift (addresses₁ n) q) (x : Fin n) (j : Nat) :
    (present (fun s => marked A a s j x)).card ≤ S.card := by
  apply Finset.card_le_card
  intro s hs
  have hm := mem_present.mp hs
  cases j with
  | zero =>
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (show
        ((basePlan (row A s)).parent x).isSome = true by simpa [marked] using hm)
    exact (h.base_port hg hy).1
  | succ j =>
    obtain ⟨_,he⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨_,hy,_⟩ := Option.bind_eq_some_iff.mp he
    exact (h.base_port hg hy).1

end RestorableShortestPaths.Distributed.Truncated
