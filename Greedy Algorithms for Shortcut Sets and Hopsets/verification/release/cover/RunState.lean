import OrderedOutput
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E

abbrev Adj := ℕ → List ℕ
def bill (V : List ℕ) (a : Adj) := ∑ x ∈ V.toFinset, (a x).length

theorem bill_set {a : Adj} (h : x ∈ V) (ys : List ℕ) :
    bill V (modifyAt a x ys) + (a x).length = bill V a + ys.length := by
  have hx := List.mem_toFinset.mpr h
  unfold bill
  rw [←Finset.add_sum_erase _ _ hx,←Finset.add_sum_erase V.toFinset (fun z => (a z).length) hx]
  have eq : (∑ z ∈ V.toFinset.erase x, (modifyAt a x ys z).length) =
      ∑ z ∈ V.toFinset.erase x, (a z).length := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [modifyAt,ite_eq_right (Ne.symm (Finset.mem_erase.mp hz).1)]
  rw [eq,modifyAt,ite_eq_left rfl];omega

structure State where
  log : Book
  seeds : List ℕ
  adj : Adj

structure Good (V : List ℕ) (G : Net) (f : Labels) (u : State) : Prop where
  run : Story V G f u.log
  sub : u.seeds ⊆ V
  sorted : u.seeds.Pairwise (fun a b => f b ≤ f a)
  todo : ∀ x∈V, x∉u.log.seen → x∈u.seeds
  arcs : ∀ x, ∀ y∈u.adj x, G x y
  opened : ∀ x y, G x y → y∈u.log.seen ∨ y∈u.adj x
  closed : ∀ x∈u.log.past, u.adj x=[]
  tgt : ∀ x y, G x y → y∈V

variable {u : State}

def weight (V : List ℕ) (u : State) :=
  u.seeds.length + bill V u.adj + (V.length-u.log.past.length)

def seedAt (u : State) (x : ℕ) (xs : List ℕ) : State := ⟨u.log.visit x,xs,u.adj⟩
def scanAt (u : State) (x y : ℕ) (ys : List ℕ) : State :=
  ⟨u.log.visit y,u.seeds,modifyAt u.adj x ys⟩
def retireAt (u : State) (x : ℕ) (xs : List ℕ) : State :=
  ⟨u.log.pop x xs,u.seeds,u.adj⟩

theorem visit_past (p : Book) (x : ℕ) : (p.visit x).past=p.past := by
  unfold Book.visit;split <;> rfl

theorem Good.seed (h : Good V G f u) (e : u.log.live=[]) (z : u.seeds=x::xs) :
    Good V G f (seedAt u x xs) ∧ weight V (seedAt u x xs)<weight V u := by
  have top : Origin V G f u.log x := by
    refine Or.inl ⟨e,fun y hy a => ?_⟩
    have m := h.todo y hy a
    have rank := h.sorted
    rw [z] at m rank
    rcases List.mem_cons.mp m with rfl|mem
    · exact le_rfl
    exact (List.pairwise_cons.mp rank).1 y mem
  have ok := h.run.visit (h.sub (by rw [z];simp : x ∈ u.seeds)) top
  refine ⟨⟨ok,fun _ a => h.sub (by rw [z];exact List.mem_cons_of_mem _ a),
    (List.pairwise_cons.mp (z ▸ h.sorted : (x::xs).Pairwise _)).2,?_,h.arcs,?_,?_,h.tgt⟩,?_⟩
  · intro y hy a
    change y∉(u.log.visit x).seen at a
    rw [visit_seen,not_or] at a
    have m := h.todo _ hy a.2
    rw [z] at m;exact (List.mem_cons.mp m).resolve_left a.1
  · intro i j g
    exact (h.opened i j g).imp_left (fun m => (visit_seen _ _ _).mpr (Or.inr m))
  · intro i m
    exact h.closed _ (by simpa only [seedAt,visit_past] using m)
  simp only [weight,seedAt,visit_past,z,List.length_cons];omega

theorem Good.edge (h : Good V G f u) (e : u.log.live=x::xs) (z : u.adj x=y::ys) :
    Good V G f (scanAt u x y ys) ∧ weight V (scanAt u x y ys)<weight V u := by
  have g := h.arcs x y (by rw [z];simp)
  have mem := h.run.bounds.sub (show x ∈ u.log.seen from List.mem_append_left _ (by rw [e];simp))
  have ok := h.run.visit (h.tgt _ _ g) (Or.inr ⟨_,_,e,g⟩)
  refine ⟨⟨ok,h.sub,h.sorted,?_,?_,?_,?_,h.tgt⟩,?_⟩
  · exact fun i hi a => h.todo i hi (fun m => a ((visit_seen _ _ _).mpr (Or.inr m)))
  · intro i j a
    apply h.arcs
    simp only [scanAt,modifyAt] at a;split at a
    · rename_i q;subst i;rw [z];exact List.mem_cons_of_mem _ a
    exact a
  · intro i j a
    simp only [scanAt,visit_seen,modifyAt]
    rcases h.opened i j a with m|m
    · exact Or.inl (Or.inr m)
    split
    · rename_i q;subst i;rw [z] at m
      exact (List.mem_cons.mp m).imp_left Or.inl
    exact Or.inr m
  · intro i a
    have old := h.closed i (by simpa only [scanAt,visit_past] using a)
    have ne : x≠i := by rintro rfl;rw [z] at old;contradiction
    simp only [scanAt,modifyAt,ite_eq_right ne,old]
  have fee := bill_set (a:=u.adj) mem ys
  rw [z,List.length_cons] at fee
  simp only [weight,scanAt,visit_past];omega

theorem Good.retire (h : Good V G f u) (e : u.log.live=x::xs) (z : u.adj x=[]) :
    Good V G f (retireAt u x xs) ∧ weight V (retireAt u x xs)<weight V u := by
  have perm := pop_perm e
  have seen (y) (g : G x y) := (h.opened x y g).resolve_right (by simp [z])
  refine ⟨⟨.pop h.run e seen,h.sub,h.sorted,?_,h.arcs,?_,?_,h.tgt⟩,?_⟩
  · exact fun i hi a => h.todo i hi (fun m => a (perm.mem_iff.mpr m))
  · exact fun i j g => (h.opened i j g).imp_left perm.mem_iff.mpr
  · intro i a;rcases List.mem_cons.mp a with rfl|m
    · exact z
    exact h.closed _ m
  have le := h.run.bounds.uniq.length_le_of_subset h.run.bounds.sub
  simp only [Book.seen,e,List.length_append,List.length_cons] at le
  simp only [weight,retireAt,Book.pop,List.length_cons];omega

end ShortcutRAM.Components
