prelude
import GirthScale

namespace Girth
open JointCover
variable {k n f N q : Nat}

/-- Dense simple graphs at all sufficiently large orders.
Only the lower density half of the conjecture is needed. -/
def Eventually (k : Nat) :=
  ∃ q n₀, 0 < q ∧ ∀ n, n₀ ≤ n → Dense k n q

def Conjecture := ∀ k, 0 < k → Eventually k

/-- A separate subsequence version, with no guarantee on gaps. -/
def Often (k : Nat) :=
  ∃ q, 0 < q ∧ ∀ M, ∃ n, M ≤ n ∧ Dense k n q

theorem trivial_base (hn : 2 ≤ n) (hk : 0 < k) (h : n*n ≤ q) :
    Dense k n q := by
  let e : Edge n := (⟨0,by omega⟩,⟨1,hn⟩)
  have he : e.1 ≠ e.2 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hs : Simple [e] := by
    refine ⟨by simp,by simpa,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    intro h
    exact he (congrArg Prod.snd (List.mem_singleton.mp h))
  refine ⟨[e],hs,?_,?_⟩
  · intro a l hc
    obtain ⟨hm,hp,_,_⟩ := hc
    obtain rfl := List.mem_singleton.mp hm
    have hnil : avoid [e] [e] = [] := by simp [avoid]
    rw [hnil] at hp
    have empty {x y : Fin n} {a : List (Fin n)} (p : Walk [] x y a) : x = y := by
      cases p with
      | stop => rfl
      | step ha => simp [Adj] at ha
    exact False.elim (he (empty hp))
  · have h1 := Nat.pow_le_pow_right (n := n) (by omega) (by omega : k+1 ≤ 2*k)
    rw [Nat.pow_mul,Nat.pow_two] at h1
    simpa using Nat.le_trans h1 (Nat.pow_le_pow_left h k)

theorem eventually_all (hk : 0 < k) {n₀ : Nat} (h : ∀ n, n₀ ≤ n → Dense k n q) :
    ∀ n, 2 ≤ n → Dense k n (max q (n₀*n₀)) := by
  intro n hn
  by_cases hle : n₀ ≤ n
  · obtain ⟨G,hs,hg,hb⟩ := h n hle
    exact ⟨G,hs,hg,Nat.le_trans hb (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) k)⟩
  · have h' : n ≤ n₀ := by omega
    exact trivial_base hn hk (Nat.le_trans (Nat.mul_le_mul h' h') (Nat.le_max_right _ _))

theorem all_finite (hk : 0 < k) {n₀ : Nat} (h : ∀ n, n₀ ≤ n → Dense k n q)
    (hN : 2 ≤ N) (hf : 0 < f) : Lower k N f (12*max q (n₀*n₀)) :=
  padded hk hN hf (eventually_all hk h)

/-- An order-uniform constant for each k. For f>N the conclusion saturates. -/
theorem saturated_7_1 (hc : Conjecture) (k : Nat) (hk : 0 < k) :
    ∃ Q : Nat, 0 < Q ∧ ∀ N f, 2 ≤ N → 0 < f → Lower k N f Q := by
  obtain ⟨q,n₀,hq,h⟩ := hc k hk
  exact ⟨12*max q (n₀*n₀),by omega,fun _ _ hN hf => all_finite hk h hN hf⟩

theorem theorem_7_1 (hc : Conjecture) (k : Nat) (hk : 0 < k) :
    ∃ Q : Nat, 0 < Q ∧ ∀ N f, 2 ≤ N → 0 < f → f ≤ N →
      ∃ G : List (Edge N), Simple G ∧
        ∀ H, FaultSpanner id G H f (2*k-1) →
          (∀ e, e ∈ H ↔ e ∈ G) ∧ f^(k-1)*N^(k+1) ≤ (Q*H.length)^k := by
  obtain ⟨Q,hQ,h⟩ := saturated_7_1 hc k hk
  refine ⟨Q,hQ,?_⟩
  intro N f hN hf hfN
  obtain ⟨B,hB,hF,hb⟩ := h N f hN hf
  refine ⟨B,hB,?_⟩
  intro H sp
  have ht := hb H sp
  rw [Nat.min_eq_left hfN] at ht
  exact ⟨(compulsory_size hB hF sp).2,ht⟩

/-- Even arbitrarily sparse sequences of dense girth examples give the
literal blow-up lower bound for every f and arbitrarily large orders. -/
theorem subsequence_7_1 (hk : 0 < k) (h : Often k) :
    ∃ q : Nat, 0 < q ∧ ∀ M, ∃ n, M ≤ n ∧ 0 < n ∧ ∀ f : Nat, 0 < f →
      ∃ B : List (Edge (n*f)), Simple B ∧ Forced B f (2*k-1) ∧
        ∀ H, FaultSpanner id B H f (2*k-1) →
          f^(k-1)*(n*f)^(k+1) ≤ (q*H.length)^k := by
  obtain ⟨q,hq,hg⟩ := h
  refine ⟨q,hq,?_⟩
  intro M
  obtain ⟨n,hn,hg'⟩ := hg (M+1)
  exact ⟨n,by omega,by omega,fun _ hf => exact_count hk (by omega) hf hg'⟩
end Girth
