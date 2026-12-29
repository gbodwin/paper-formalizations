import PathDiscrepancy.Rooted
/-! §7.2. A retained column receives +1 exactly when it is the odd-numbered
retained column on the route away from the root. Edges are unordered. -/
namespace PathDiscrepancy.Tree
open Ordered
variable {V X : Type*} [DecidableEq X] {a : V → V → Prop} {r : V} {b : V → List V}

def parity (Y : Finset X) (p : List X) : ℤ := ((retain Y p).length % 2 : ℕ)
def term (Y : Finset X) (c : X → Bool) (x : X) : ℤ := if x ∈ Y then sign (c x) else 0

theorem parity_bound (Y : Finset X) (p : List X) :
    0 ≤ parity Y p ∧ parity Y p ≤ 1 := by unfold parity; omega

theorem term_bound (Y : Finset X) (c : X → Bool) (x : X) :
    -1 ≤ term Y c x ∧ term Y c x ≤ 1 := by
  unfold term sign
  split_ifs <;> omega

theorem parity_step (Y : Finset X) (c : X → Bool) (x : X) (t : List X)
    (eq : c x = true ↔ parity Y (x::t) = 1) :
    term Y c x = parity Y (x::t) - parity Y t := by
  unfold term sign
  simp only [eq]
  by_cases mem : x ∈ Y
  · simp [parity,retain,mem]
    split <;> omega
  simp [parity,retain,mem]

theorem answer (Y : Finset X) (c : X → Bool) (p : List X) (nd : p.Nodup) :
    linearAnswer Y p.toFinset c = (p.map (term Y c)).sum := by
  rw [linearAnswer_eq,← List.sum_toFinset _ nd,Finset.inter_comm,
    ← Finset.filter_mem_eq_inter,Finset.sum_filter]
  rfl

theorem vertex [DecidableEq V] (g : Rooted a r b) (Y : Finset V) :
    ∃ c : V → Bool, ∀ p : List V, p.Nodup → p.IsChain a →
      |linearAnswer Y p.toFinset c| ≤ 3 := by
  let H := fun x => parity Y (b x)
  let c := fun x => decide (H x = 1)
  have d : ∀ x y, down b x y → term Y c y + 0 = H y - H x := by
    intro x y h
    simp only [add_zero,H,show b y = y::b x from h]
    exact parity_step Y c y (b x) (by simp [c,H,show b y = y::b x from h])
  refine ⟨c,fun p nd hp => ?_⟩
  have h := uniform g (term Y c) (fun _ => 0) H (fun _ => parity_bound _ _)
    (term_bound Y c) d p nd hp
  rw [answer _ _ _ nd]
  simpa [charge] using h

theorem edge_child {x y u v : V} (f : down b x y) (h : down b u v)
    (eq : s(u,v) = s(x,y)) : v = y := by
  have key : (u,v) = (x,y) ∨ (u,v) = (y,x) := (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (x,y))).mp eq
  rcases key with e|e
  · exact congrArg Prod.snd e
  · have a : u = y := congrArg Prod.fst e
    have c : v = x := congrArg Prod.snd e
    subst u v
    unfold down at f h
    have l := congrArg List.length f
    have k := congrArg List.length h
    simp only [List.length_cons] at l k
    omega

theorem edge (g : Rooted a r b) [DecidableEq V] (Y : Finset (Sym2 V)) :
    ∃ c : Sym2 V → Bool, ∀ p : List V, p.Nodup → p.IsChain a →
      |linearAnswer Y (Edges.row p) c| ≤ 3 := by
  classical
  let H := fun x => parity Y (Edges.edges (b x))
  let c := fun e : Sym2 V => decide (∃ u v, down b u v ∧ s(u,v) = e ∧ H v = 1)
  have d : ∀ x y, down b x y → (0:ℤ) + term Y c s(x,y) = H y - H x := by
    intro x y h
    have eq : Edges.edges (b y) = s(x,y)::Edges.edges (b x) := by
      obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp (g.path x).1
      rw [show b y = y::b x from h,e,Sym2.eq_swap]
      rfl
    have test : c s(x,y) = true ↔ H y = 1 := by
      simp only [c,decide_eq_true_eq]
      constructor
      · rintro ⟨u,v,k,same,val⟩
        rwa [edge_child h k same] at val
      exact fun val => ⟨x,y,h,rfl,val⟩
    rw [zero_add]
    simp only [H,eq] at test ⊢
    exact parity_step Y c _ _ test
  refine ⟨c,fun p nd hp => ?_⟩
  have h := uniform g (fun _ => 0) (term Y c) H (fun _ => parity_bound _ _)
    (fun _ => by omega) d p nd hp
  rw [Edges.row,answer _ _ _ (Edges.simple nd)]
  simpa [charge] using h

end PathDiscrepancy.Tree
