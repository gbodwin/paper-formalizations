import VFTEmulators.VarOnlineSize
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [protocol : PathRule V] [DecidableEq V] {k f : ℕ}
local notation "N" => Fintype.card V

theorem var_algorithm2_rate (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => selectedScan X.G X.W f k (32*k*d) d
      (full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N f k (output t).card := by
  obtain ⟨df,large⟩ := (exactChoice N f pk).1
  obtain ⟨E,rare,all,size⟩ := var_onlineSize X hf pk hk (positiveChoice N pk hf) df large
  exact ⟨E,rare,all,fun t ht => ⟨(size t ht).2,sizeRate pk hf (size t ht).2⟩⟩

/-- Even when the stretch parameter exceeds the graph order the same scan works.
No change to the gate or to the sampling law in either branch of this proof. -/
theorem selected_rate (X : Input V) (hf : 0 < f) (pk : 0 < k) :
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => selectedScan X.G X.W f k (32*k*d) d
      (full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N f k (output t).card := by
  by_cases small : k ≤ N
  · exact var_algorithm2_rate X hf pk small
  intro d Ω output
  refine ⟨∅,by simp,fun _ => selectedStretch _ _ _ _ _ _ pk _,?_⟩
  intro t _
  have hd : 0 < d := positiveChoice N pk hf
  have large : N ≤ 16*k*d := by
    apply le_trans (show N ≤ 16*k by omega)
    exact Nat.le_mul_of_pos_right _ hd
  have bound : (output t).card ≤ cap N k d :=
    (Dual.graph_order _).trans ((Nat.mul_le_mul_right N large).trans
      ((le_max_left _ _).trans (Nat.le_add_right ..)))
  exact ⟨bound,sizeRate pk hf bound⟩

omit protocol in
theorem path_conventions (X : Input V) (hf : 0 < f) (pk : 0 < k) (simple one : Bool) :
    letI := convention V simple one
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => selectedScan X.G X.W f k (32*k*d) d
      (full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N f k (output t).card := by
  let localRule := convention V simple one
  exact selected_rate X hf pk

omit protocol [Fintype V] [DecidableEq V] in
theorem one_representative (p : List V) (x y : V) (ne : x ≠ y) (nd : p.Nodup) :
    (convention V true true).accepts p x y ↔
      ¬ (convention V true true).accepts p.reverse y x := by
  constructor
  · intro a b
    exact exclusive ne (a.2 rfl) (b.2 rfl)
  intro no
  exact ((convention V true true).covers p x y ne nd).resolve_right no

/-- Freeze all other lengths. Even after imposing any event invariant under replacing
this single coordinate, each var_offered trial is exactly var_uniform. -/
theorem offered_uniform {j d : ℕ} (X : Input V) (f k b : ℕ)
    (base : PathCoins V d) (i : Idx V j) (z : Fin (d^j))
    (A : Slice V d j → Prop)
    (stable : ∀ c a, A (Function.update c i a) ↔ A c) :
    let eligible := fun c => A c ∧ i ∈ var_trials X f k b base c
    d^j * (univ.filter (fun c => eligible c ∧ c i = z)).card =
      (univ.filter eligible).card := by
  intro eligible
  have same (c : Slice V d j) (a : Fin (d^j)) : eligible (Function.update c i a) ↔ eligible c :=
    and_congr (stable c a) (var_predictable X f k b base (fun _ _ _ => True) c i i a le_rfl)
  let swap := fun p : Slice V d j × Fin (d^j) => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have h := Equiv.sum_comp (Equiv.ofBijective swap inv.bijective)
    (fun p : Slice V d j × Fin (d^j) => if eligible p.1 ∧ p.1 i = z then (1:ℕ) else 0)
  change ∑ p : Slice V d j × Fin (d^j),
    (if eligible (Function.update p.1 i p.2) ∧ Function.update p.1 i p.2 i = z then (1:ℕ) else 0) = _ at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have cnt (c : Slice V d j) :
      (∑ a : Fin (d^j), if eligible (Function.update c i a) ∧
        Function.update c i a i = z then (1:ℕ) else 0) = if eligible c then 1 else 0 := by
    by_cases e : eligible c <;> simp [same,e]
  simp_rw [cnt] at h
  rw [sum_boole,Nat.cast_id] at h
  have right (c : Slice V d j) :
      (∑ _a : Fin (d^j), if eligible c ∧ c i = z then (1:ℕ) else 0) =
        d^j * (if eligible c ∧ c i = z then (1:ℕ) else 0) := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  change _ = ∑ c : Slice V d j, ∑ _a : Fin (d^j),
    if eligible c ∧ c i = z then (1:ℕ) else 0 at h
  simp_rw [right] at h
  rw [← mul_sum,sum_boole,Nat.cast_id] at h
  exact h.symm
end
end VFTEmulators.Inter
