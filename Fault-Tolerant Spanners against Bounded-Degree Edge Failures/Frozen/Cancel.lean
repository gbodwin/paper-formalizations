prelude
import Center
namespace TraceBound
open JointCover Coins LocalGraph
variable {n b : Nat} {e : E n} {l : List (E n)}

def factor (b k : Nat) : Int := ((b : Int)-1)^k + ((b : Int)-1)*(-1)^k
theorem identity (hb : 0 < b) (he : e.1 ≠ e.2) (l : List (E n)) :
    avg b l * b = factor b (freq e l) * avg b (dropEdge e l) := by
  let F (f : State n) := prod b f (dropEdge e l)
  let A := ((b : Int)-1)^freq e l
  let C := (-1 : Int)^freq e l
  have h (f : State n) : prod b f l = C*F f + (A-C)*(if f e then F f else 0) := by
    rw [(separate e l f).1]
    unfold entry A C F
    cases f e <;> simp [he] <;> grind
  have hs := signed_heads hb (F := F) (avoids b e l)
  unfold avg
  rw [congrZ (fun f _ => h f),plus,left,left,Int.add_mul,Int.mul_assoc (A-C),hs]
  change C*Z _ F * _ + (A-C)*Z _ F = (A+((b : Int)-1)*C)*Z (samples n b) F
  grind

theorem factor_le (hb : 0 < b) {k : Nat} (hk : 1 ≤ k) :
    (factor b k).natAbs ≤ 2*b^k := by
  unfold factor
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,show (-1 : Int).natAbs = 1 by decide,
    Nat.one_pow,Nat.mul_one,Nat.two_mul]
  have h : ((b : Int)-1).natAbs ≤ b := by omega
  exact Nat.add_le_add (Nat.pow_le_pow_left h _) (Nat.le_trans h
    (by simpa using Nat.pow_le_pow_right hb hk))

theorem charge (hb : 0 < b) {s : List (E n)} (hd : s.Nodup)
    (hs : ∀ a ∈ s, a ∈ l ∧ a.1 ≠ a.2) (hn : avg b l ≠ 0) :
    2*s.length ≤ l.length ∧
    (avg b l).natAbs*b^s.length ≤ (samples n b).length*b^l.length*2^s.length := by
  induction s generalizing l with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_le,true_and]
    exact Nat.le_trans (triangle _ _) (Nat.le_trans (mono (fun f _ => envelope hb f l))
      (Nat.le_of_eq (mconst _ _)))
  | cons a s ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hd
    obtain ⟨hm,he⟩ := hs a (.head _)
    have hp : 1 ≤ freq a l := by simpa [hit,freq] using summand hm (hit a)
    have eq := identity hb he l
    have zero : factor b (freq a l) * avg b (dropEdge a l) ≠ 0 := by
      rw [← eq]; exact Int.mul_ne_zero hn (by omega)
    have hf : freq a l ≠ 1 := by intro hh; apply zero; rw [hh,factor]; grind
    have hn' : avg b (dropEdge a l) ≠ 0 := fun hx => zero (by rw [hx,Int.mul_zero])
    have hs' : ∀ z ∈ s, z ∈ dropEdge a l ∧ z.1 ≠ z.2 := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := hs z (.tail _ hz)
      exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true (fun h => ha (h ▸ hz))⟩,h₂⟩
    obtain ⟨h₁,h₂⟩ := ih hnd hs' hn'
    have len := (separate a l (fun _ => false) (b := b)).2
    refine ⟨by rw [List.length_cons];omega,?_⟩
    rw [List.length_cons,Nat.pow_succ b,Nat.pow_succ 2,Nat.mul_comm (b^s.length),
      ← Nat.mul_assoc,← show (avg b l * b).natAbs = (avg b l).natAbs*b by simp [Int.natAbs_mul],
      eq,Int.natAbs_mul,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul (factor_le hb hp) h₂)
    rw [len,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
end TraceBound
