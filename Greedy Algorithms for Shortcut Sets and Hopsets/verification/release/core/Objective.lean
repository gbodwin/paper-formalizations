import Inserted
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

open Finset

theorem pack_inv (a b : Fin c.n) :
    (a.val*c.n+b.val)/c.n = a.val ∧ (a.val*c.n+b.val)%c.n = b.val := by
  have hp : 0 < c.n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  rw [Nat.mul_comm a.val c.n,Nat.mul_add_div hp,Nat.div_eq_of_lt b.isLt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]
  exact ⟨rfl,rfl⟩

theorem unpack {j : ℕ} (hj : j < c.n*c.n) :
    ∃ a b : Fin c.n, a.val*c.n+b.val = j := by
  have hp : 0 < c.n := Nat.pos_of_ne_zero (fun h => by simp [h] at hj)
  exact ⟨⟨j/c.n,(Nat.div_lt_iff_lt_mul hp).mpr hj⟩,⟨j%c.n,Nat.mod_lt _ hp⟩,
    by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem score_eq (M : Model c T m H) (A : Initial c m (pos c)) (u v : Fin c.n)
    (huv : (u,v) ∈ candidates T.G) :
    score c (post c m) u.val v.val = T.potential (insert (u,v) H) := by
  classical
  let f := fun k => entryPrice c (post c m) u.val v.val (k/c.n) (k%c.n)
  have sum (k : ℕ) : subtotal c (post c m) u.val v.val k = ∑ j ∈ range k, f j := by
    induction k with
    | zero => simp [subtotal]
    | succ k ih => rw [subtotal,sum_range_succ,ih]
  rw [score,sum]
  symm
  have full : T.important = univ.filter (· ∈ T.important) := by ext; simp
  unfold ChainDistance.Context.potential
  conv_lhs => arg 1; rw [full]
  rw [sum_filter]
  apply sum_bij (fun p _ => p.1.val*c.n+p.2.val)
  · intro p _; exact mem_range.mpr (packed p.1.isLt p.2.isLt)
  · intro p _ q _ h
    have e := (distinct p.2.isLt q.2.isLt).mp h
    exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
  · intro j hj
    obtain ⟨a,b,e⟩ := unpack (mem_range.mp hj)
    exact ⟨(a,b),mem_univ _,e⟩
  · rintro ⟨s,t⟩ _
    dsimp [f]
    rw [(pack_inv s t).1,(pack_inv s t).2]
    split
    · rename_i h; exact (contribution_eq M A s t u v huv h).symm
    · rename_i h
      have z := not_not.mp (fun x => h ((flag M s t).mp x))
      simp [entryPrice,z]

theorem peak_bound (c : Config) (m : Mem) (D k : ℕ) :
    peak c m k ≤ D ↔ ∀ j < k, observed c m (j/c.n) (j%c.n) ≤ D := by
  induction k with
  | zero => simp [peak]
  | succ k ih =>
    rw [peak,max_le_iff,ih]
    constructor
    · rintro ⟨h,b⟩ j hj
      by_cases e : j=k
      · subst j; exact b
      exact h j (by omega)
    exact fun h => ⟨fun j hj => h j (by omega),h k (by omega)⟩

theorem live_iff (M : Model c T m H) (A : Initial c m (pos c)) {D : ℕ}
    (hd : word c (register m 2) = D) :
    ¬live c (act c tabulate m) ↔ T.stopped D H := by
  rw [live,not_lt,reg_fixed (space c) tabulate _ (by decide +kernel),hd,peak_bound]
  constructor
  · rintro h ⟨s,t⟩ ht
    have e := h _ (packed s.isLt t.isLt)
    rw [(pack_inv s t).1,(pack_inv s t).2,observed_eq (space c) _ s.isLt t.isLt,
      ite_eq_right ((M.demands s t).mpr ht),M.price A (T.important_spec ht).1] at e
    exact e
  · intro h j hj
    obtain ⟨s,t,rfl⟩ := unpack hj
    rw [(pack_inv s t).1,(pack_inv s t).2,observed_eq (space c) _ s.isLt t.isLt]
    split
    · omega
    rename_i nz
    have ht := (M.demands s t).mp nz
    rw [M.price A (T.important_spec ht).1]
    exact h _ ht
end ShortcutRAM.Pre
