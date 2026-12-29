import ShortcutComm.Bypass
import ShortcutComm.Recover
import ShortcutComm.Sampling

/-! Lemma 27. Edges incident with deleted vertices are discarded.
The vertex type stays fixed for all protocols. -/

namespace ShortcutComm.Bypass
open Labels Protocol Cover Sampling
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]
  {G A B : Graph V} {s : State V} {K D : ℕ}

theorem Invariant.length_le (h : Invariant G K s) (hk : 0 < K)
    (hn : Fintype.card V ≤ K * D) : s.paths.length ≤ D := by
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [← h.size,Nat.mul_comm D]
  exact le_trans (Finset.card_le_univ _) hn

def Finished (G : Graph V) (K : ℕ) (s : State V) : Prop :=
  ∀ x xs, x ∉ removed s → Route (residual s G) x xs → (x :: xs).length < K

omit [Fintype V] in
theorem finished_short (h : Finished G K s) (hk : 1 ≤ K) : Short (residual s G) K := by
  intro x xs p
  by_cases hx : x ∈ removed s
  · cases p with
    | stop => exact hk
    | step e => exact (e.1 hx).elim
  · exact le_of_lt (h x xs hx p)

def loop (K : ℕ) : ℕ → State V → Protocol (Graph V) (Graph V) (State V)
  | 0, s => done s
  | fuel+1, s =>
    ((Capped.find V K).localize (residual s) (residual s)).bind fun p =>
      if p = [] then done s
      else ((PathBFS.pathBFS p).localize (residual s) (residual s)).bind fun T =>
        loop K fuel (next s p T)

theorem loop_spec (h : Invariant (A ⊔ B) K s) (hg : DAG (A ⊔ B))
    (hk : 2 ≤ K) (hk' : K ≤ Fintype.card V) (hn : Fintype.card V ≤ K * D)
    (fuel : ℕ) (hf : D < fuel + s.paths.length) :
    let p := loop K fuel s
    Invariant (A ⊔ B) K (p.out A B) ∧ Finished (A ⊔ B) K (p.out A B) ∧
    p.cost A B ≤ fuel * (26 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by
  induction fuel generalizing s with
  | zero =>
    have := h.length_le (by omega) hn
    omega
  | succ fuel ih =>
    have hd : DAG (residual s A ⊔ residual s B) := by rw [residual_sup]; exact h.dag hg
    obtain ⟨hw,hb⟩ := Capped.find_spec (by omega) hk' hd
    rw [residual_sup] at hw
    simp only [loop,out_bind,cost_bind,out_localize,cost_localize]
    generalize he : (Capped.find V K).out (residual s A) (residual s B) = p at hw ⊢
    have eq : 26 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) =
        10 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) +
        16 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by ring
    rw [Nat.succ_mul fuel]
    rcases hw with ⟨rfl,hs⟩ | ⟨x,xs,rfl,w,hl⟩
    · simp only [↓reduceIte,out_done,cost_done]
      refine ⟨h,fun a as' _ r => ?_,by omega⟩
      have := hs a as' r
      omega
    · simp only [List.cons_ne_nil,↓reduceIte,out_bind,cost_bind,out_localize,cost_localize]
      obtain ⟨ht,_⟩ := PathBFS.pathBFS_spec (x :: xs) (residual s A) (residual s B)
      have hb' := PathBFS.pathBFS_bits (x :: xs) (residual s A) (residual s B)
      rw [residual_sup] at ht
      obtain ⟨hi,hs,hc⟩ := ih (h.extend hg hk w hl ht)
        (by simp only [next,List.length_cons]; omega)
      exact ⟨hi,hs,by omega⟩

def singles (V : Type) [Fintype V] : State V :=
  ⟨(Finset.univ : Finset V).toList.map (fun x => [x]),⊥,⊥⟩

theorem singles_all (V : Type) [Fintype V] [DecidableEq V] (x : V) :
    x ∈ removed (singles V) :=
  mem_pathSet.mpr ⟨[x], List.mem_map.mpr ⟨x,by simp,rfl⟩,List.mem_cons_self⟩

theorem singles_spec (G : Graph V) : Invariant G 1 (singles V) ∧ Finished G 1 (singles V) := by
  refine ⟨⟨?_,?_,bot_le,bot_le,bot_le,fun x _ hx => (hx (singles_all V x)).elim⟩,
    fun x _ hx => (hx (singles_all V x)).elim⟩
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    simp
  · simp only [singles,List.pairwise_map]
    have h : (Finset.univ : Finset V).toList.Pairwise (· ≠ ·) := Finset.nodup_toList _
    exact h.imp (by intro a b h; simp [h])

def reduce (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) :
    Protocol (Graph V) (Graph V) (State V) :=
  let K := ceilDiv (Fintype.card V) D
  if K = 1 then done (singles V) else loop K (D+1) (start V)

theorem ceil_bounds {n : ℕ} (hd : 1 ≤ D) (hn : D ≤ n) :
    1 ≤ ceilDiv n D ∧ ceilDiv n D ≤ n ∧ ceilDiv n D * D ≤ 2 * n := by
  have hu := ceil_upper n hd
  have hl := ceil_lower n hd
  have h1 : 1 ≤ ceilDiv n D := by
    by_contra! h
    have he : ceilDiv n D = 0 := by omega
    rw [he,Nat.zero_mul] at hu
    omega
  have hm := Nat.mul_le_mul_left n hd
  rw [Nat.mul_one] at hm
  refine ⟨h1,?_,by omega⟩
  by_contra! h
  have := Nat.mul_le_mul_right D h
  rw [Nat.succ_mul] at this
  omega

theorem reduce_spec (hg : DAG (A ⊔ B)) (hd : 1 ≤ D) (hn : D ≤ Fintype.card V) :
    let p := reduce V D
    let s := p.out A B
    let K := ceilDiv (Fintype.card V) D
    Invariant (A ⊔ B) K s ∧ Finished (A ⊔ B) K s ∧ s.paths.length ≤ D ∧
    p.cost A B ≤ (D+1) * (26 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1)) := by
  obtain ⟨hk,hk',_⟩ := ceil_bounds hd hn
  have hu := ceil_upper (Fintype.card V) hd
  simp only [reduce]
  split
  · rename_i he
    obtain ⟨hi,hf⟩ := singles_spec (A ⊔ B)
    rw [he] at hu ⊢
    exact ⟨hi,hf,hi.length_le (by decide) hu,Nat.zero_le _⟩
  · rename_i he
    obtain ⟨hi,hf,hc⟩ := loop_spec (start_spec _ _) hg (by omega) hk' hu (D+1)
      (by simp [start])
    exact ⟨hi,hf,hi.length_le hk hu,hc⟩

end
end ShortcutComm.Bypass
