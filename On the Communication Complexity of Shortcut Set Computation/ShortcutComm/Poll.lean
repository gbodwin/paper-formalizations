import ShortcutComm.Condensation

/-! Messages of Lemma 26. The stack is stored top first. Scanning it
skips an already examined vertex as a possible head of an eligible edge.
The players use their own graphs and send one optional edge each. -/

namespace ShortcutComm.SCC
open Protocol
noncomputable section
variable {V : Type} [DecidableEq V] {G A B : Graph V} {f : V → V}
  {p : List V} {U : Finset V} {x y : V} {a b : Option (V × V)}

def NoExit (G : Graph V) (f : V → V) (U : Finset V) (x : V) : Prop :=
  ∀ y ∈ U, ¬cond f G x y

inductive Pick (G : Graph V) (f : V → V) :
    Finset V → List V → Option (V × V) → Prop where
  | empty (U : Finset V) : Pick G f U [] none
  | send {U : Finset V} {x y : V} {p : List V} (hy : y ∈ U) (e : cond f G x y) :
      Pick G f U (x :: p) (some (x,y))
  | skip {U : Finset V} {x : V} {p : List V} {a : Option (V × V)}
      (h : NoExit G f U x) (rest : Pick G f (U.erase x) p a) :
      Pick G f U (x :: p) a

open Classical in
def scan (f : V → V) (G : Graph V) : Finset V → List V → Option (V × V)
  | _, [] => none
  | U, x :: p => if h : ∃ y ∈ U, cond f G x y then some (x,h.choose)
      else scan f G (U.erase x) p

theorem scan_spec (f : V → V) (G : Graph V) (U : Finset V) (p : List V) :
    Pick G f U p (scan f G U p) := by
  induction p generalizing U with
  | nil => exact .empty _
  | cons x p ih =>
    rw [scan]
    split
    · rename_i h; exact .send h.choose_spec.1 h.choose_spec.2
    · rename_i h; exact .skip (fun y hy e => h ⟨y,hy,e⟩) (ih _)

def choose : List V → Option (V × V) → Option (V × V) → Option (V × V)
  | [], _, _ => none
  | x :: p, a, b => if a.map Prod.fst = some x then a
      else if b.map Prod.fst = some x then b else choose p a b

theorem Pick.tail_mem (h : Pick G f U p a) (hx : a.map Prod.fst = some x) : x ∈ p := by
  induction h with
  | empty => contradiction
  | send => simp at hx; subst x; exact List.mem_cons_self
  | skip _ _ ih => exact List.mem_cons_of_mem _ (ih hx)

theorem combine (h : p.Nodup) (ha : Pick A f U p a) (hb : Pick B f U p b) :
    Pick (A ⊔ B) f U p (choose p a b) := by
  induction p generalizing a b U with
  | nil => exact .empty _
  | cons x p ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    cases ha with
    | send hy e => simp only [choose,Option.map_some,↓reduceIte]; exact .send hy (cond_mono f le_sup_left _ _ e)
    | skip h1 ha =>
      have hna : a.map Prod.fst ≠ some x := fun eq => hn (ha.tail_mem eq)
      simp only [choose,hna,↓reduceIte]
      cases hb with
      | send hy e => simp only [Option.map_some,↓reduceIte]; exact .send hy (cond_mono f le_sup_right _ _ e)
      | skip h2 hb =>
        have hnb : b.map Prod.fst ≠ some x := fun eq => hn (hb.tail_mem eq)
        simp only [hnb,↓reduceIte]
        refine .skip ?_ (ih ht ha hb)
        intro y hy e
        rw [← cond_sup] at e
        exact Or.elim e (h1 y hy) (h2 y hy)

variable [Fintype V]

def poll (f : V → V) (U : Finset V) (p : List V) :
    Protocol (Graph V) (Graph V) (Option (V × V)) :=
  let message := fun G => scan f G U p
  (exchange message message).map fun m => choose p m.1 m.2

theorem poll_spec (f : V → V) (U : Finset V) (h : p.Nodup) (A B : Graph V) :
    Pick (A ⊔ B) f U p ((poll f U p).out A B) ∧
    (poll f U p).cost A B ≤ 4 * Nat.clog 2 (Fintype.card V + 1) := by
  simp only [poll,out_map,cost_map,out_exchange,cost_exchange]
  exact ⟨combine h (scan_spec _ _ _ _) (scan_spec _ _ _ _),
    le_trans (Nat.mul_le_mul_left 2 (edge_width V)) (by rw [←Nat.mul_assoc])⟩

end
end ShortcutComm.SCC
