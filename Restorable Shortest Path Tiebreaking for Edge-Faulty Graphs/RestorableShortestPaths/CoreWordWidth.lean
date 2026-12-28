import RestorableShortestPaths.CoreWordNetwork

/-!
# Short register bounds for every sampled table

No isolation event is required for these machine-width bounds. They apply
also to unsuccessful words and to offers discarded during a relaxation.
-/

namespace RestorableShortestPaths.BFS.Word

open Randomized

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {w : Arc V → Int}
    {s x : V} {net : Network V} {k n m c K : Nat} {st : State V} {b : Entry V}

def Bounded (net : Network V) (K : Nat) : Prop :=
  ∀ x y d, (y,d) ∈ net x → 0 ≤ d ∧ d ≤ (K : Int)

def Within (K k : Nat) (st : State V) : Prop :=
  ∀ {x b}, st.table x = some b → 0 ≤ b.weight ∧ b.weight ≤ ((k*K : Nat) : Int)

omit [DecidableEq V] in
theorem extend_within (hn : Represents G w net) (hw : Bounded net K) (hi : Within K k st)
    (he : (x,b) ∈ expand net st) :
    0 ≤ b.weight ∧ b.weight ≤ (((k+1)*K : Nat) : Int) := by
  obtain ⟨y,_,e,hy,ha,rfl⟩ := (mem_expand hn).mp he
  have h₁ := hi hy
  have h₂ := hw y x (w (y,x)) ((hn _ _ _).mpr ⟨ha,rfl⟩)
  simp only [extend,Nat.succ_mul,Int.natCast_add]
  omega

theorem run_within (hn : Represents G w net) (hw : Bounded net K) (s : V) (k : Nat) :
    Within K k (run net s k) := by
  induction k with
  | zero =>
    intro x b he
    by_cases hx : x = s
    · subst x
      simp [run,initial] at he
      subst b
      simp
    · simp [run,initial,hx] at he
  | succ k ih =>
    intro x b he
    rw [run,step] at he
    rcases load_from he with hold | hnew
    · have h := ih hold
      rw [Nat.succ_mul,Int.natCast_add]
      omega
    · exact extend_within hn hw ih hnew

def Fits (net : Network V) (n bits : Nat) : Prop :=
  (∀ (s : V) (k : Nat), k ≤ n → ∀ x b, (run net s k).table x = some b →
    b.weight.natAbs < 2^bits) ∧
  (∀ (s : V) (k : Nat), k < n → ∀ x b, (x,b) ∈ expand net (run net s k) →
    b.weight.natAbs < 2^bits)

theorem fits (hn : Represents G w net) {d : Nat} (hw : Bounded net (2^d)) (n : Nat) :
    Fits net n (n.log2+1+d) := by
  have bound (k : Nat) (hk : k ≤ n) (a : Int) (ha : 0 ≤ a ∧ a ≤ ((k*2^d : Nat) : Int)) :
      a.natAbs < 2^(n.log2+1+d) := by
    have h : a.natAbs ≤ k*2^d := by
      rw [← Int.ofNat_le,Int.natAbs_of_nonneg ha.1]
      exact ha.2
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt hk Nat.lt_log2_self) (Nat.pow_pos (by decide)))
  exact ⟨fun s k hk _ _ h => bound _ hk _ (run_within hn hw s k h),
    fun s k hk _ _ h => bound _ hk _ (extend_within hn hw (run_within hn hw s k) h)⟩

variable {edge : Fin m → Arc (Fin n)}

theorem bounded (edge : Fin m → Arc (Fin n)) (a : Draw n m c) :
    Bounded (adjacency edge a) (2^(shiftBits n m 1 c+1)) := by
  intro x y d h
  rw [adjacency,fromWords,pack_mem] at h
  obtain ⟨e,w,hm,he⟩ := h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
  have hb : (a i).val < 2^(shiftBits n m 1 c) := (a i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold shiftBits;omega))
  have hbi : ((a i).val : Int) < 2^(shiftBits n m 1 c) := by exact_mod_cast hb
  rw [Int.natCast_pow,Int.pow_succ]
  rcases he with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> unfold rawLabel <;> norm_num <;> omega

def wordBits (n m c : Nat) := n.log2 + 1 + (shiftBits n m 1 c + 1)

theorem small_width (hn : 2 ≤ n) (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    wordBits n m c ≤ (42+4*c)*n.log2 := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have h := row_bits (c := c) hn (Nat.le_refl 1) hm
  unfold wordBits
  rw [Nat.mul_one,Nat.add_mul] at h
  rw [Nat.add_mul]
  omega

theorem registers {H : Graph (Fin n)} (h : Presentation H (List.ofFn edge)) (a : Draw n m c) :
    Fits (adjacency edge a) n (wordBits n m c) :=
  fits (represents h (rawLabel a) _) (bounded edge a) _

end RestorableShortestPaths.BFS.Word
