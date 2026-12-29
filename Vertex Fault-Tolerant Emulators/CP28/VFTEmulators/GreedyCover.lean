import VFTEmulators.Scan
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {W : Sym2 V → ℝ≥0∞}
    {k f d : ℕ} {s : Ledger V}
local notation "N" => Fintype.card V

def loop (f k d : ℕ) : List (Sym2 V) → Ledger V → Ledger V × ℕ
  | [],s => (s,0)
  | e::es,s =>
    let a := advance f k d s e
    let r := loop f k d es a.1
    (r.1,a.2+r.2)

theorem loop_valid (hk : 0 < k) (h : Good G f k d s) (es : List (Sym2 V))
    (inp : ∀ e ∈ es, e ∈ G) (nd : es.Nodup) (order : es.Pairwise fun a b => W a ≤ W b)
    (init : ∀ a ∈ s.1.toFinset, ∀ e ∈ es, a ≠ e ∧ W a ≤ W e) :
    let r := loop f k d es s
    Good G f k d r.1 ∧ s.1.toFinset ⊆ r.1.1.toFinset ∧ s.2 ≤ r.1.2 ∧
    (∀ e ∈ es, resolved G (undirected W) f (2*k-1) (f*d^(k-1)) r.1 e) ∧
    r.2 ≤ es.length * coverBound N k := by
  induction es generalizing s with
  | nil => exact ⟨h,Subset.rfl,le_rfl,by simp,by simp [loop]⟩
  | cons e es ih =>
    obtain ⟨miss,dup⟩ := List.nodup_cons.mp nd
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have fresh : e ∉ s.1.toFinset := fun mem => (init _ mem _ (by simp)).1 rfl
    obtain ⟨good,sol,inc,le,sub,work⟩ := step_valid hk h (inp e (by simp)) fresh
      (fun a ha => (init a ha e (by simp)).2)
    obtain ⟨last,inc',le',rest,work'⟩ := ih good (fun a m => inp a (List.mem_cons_of_mem _ m))
      dup tail (by
        intro a m b hb
        rcases mem_insert.mp (sub m) with rfl|u
        · exact ⟨fun eq => miss (eq.symm ▸ hb),first b hb⟩
        exact init a u b (List.mem_cons_of_mem _ hb))
    refine ⟨last,Subset.trans inc inc',le.trans le',?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact sol.mono inc' le'
      exact rest a m
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add work work'

def greedyCover (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k d : ℕ) :=
  loop f k d (schedule G W) ([],0)

theorem scan_valid (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f d : ℕ) (hk : 0 < k) :
    let r := greedyCover G W f k d
    Good G f k d r.1 ∧
    deferred G r.1.1.toFinset (undirected W) r.1.2 f (2*k-1) (f*d^(k-1)) ∧
    r.2 ≤ G.card * coverBound N k := by
  have start : Good G f k d ([],0) := ⟨.start,by simp,by simp,by simp⟩
  obtain ⟨order,nd,mem⟩ := ordered G W
  obtain ⟨good,_,_,all,work⟩ := loop_valid hk start (schedule G W) (fun e => (mem e).mp)
    nd order (by simp)
  have eq : (schedule G W).length = G.card := by simp [schedule]
  rw [eq] at work
  exact ⟨good,fun F hf x y hx hy edge => all _ ((mem _).mpr edge.2) F hf x y rfl hx hy edge,work⟩

end
end VFTEmulators.Dual
