prelude
import Factorial
namespace Rounding
open JointCover Sample Host Fabric
variable {A I : Type} [DecidableEq A] {xs : List A} {seeds : List I} {d : I}
  {w : A → I → Nat} {C j : Nat}

/-- Uniform on the list, including repeated seeds. Each tagged link gets its own draw. -/
def draw (d : I) (seeds : List I) : List A → List (A → I)
  | [] => [fun _ => d]
  | a::xs => seeds.flatMap fun i =>
      (draw d seeds xs).map fun f b => if b = a then i else f b

theorem length_draw (d : I) (seeds : List I) (xs : List A) :
    (draw d seeds xs).length = seeds.length^xs.length := by
  induction xs with
  | nil => simp [draw]
  | cons a xs ih =>
    rw [draw,List.length_flatMap,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    simpa [mass,ih] using mconst seeds (seeds.length^xs.length)

theorem valid {f : A → I} (hf : f ∈ draw d seeds xs) : ∀ a ∈ xs, f a ∈ seeds := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [draw] at hf
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    intro a ha
    change (if a = x then i else g a) ∈ seeds
    split
    next he => exact hi
    next he => exact ih hg _ ((List.mem_cons.mp ha).resolve_left he)

def value (xs : List A) (w : A → I → Nat) (f : A → I) := mass xs fun a => w a (f a)
def total (xs : List A) (w : A → I → Nat) (seeds : List I) :=
  mass xs (fun a => mass seeds (w a))
def moment (d : I) (seeds : List I) (xs : List A) (w : A → I → Nat) (k : Nat) :=
  mass (draw d seeds xs) (fun f => fall seeds.length k (value xs w f))

theorem expand {a : A} (hn : a ∉ xs) (hw : ∀ i ∈ seeds, w a i ≤ 1) (k : Nat) :
    moment d seeds (a::xs) w (k+1) =
    seeds.length*moment d seeds xs w (k+1) +
      mass seeds (w a)*((k+1)*seeds.length*moment d seeds xs w k) := by
  let B := seeds.length
  let M := moment d seeds xs w
  unfold moment
  rw [draw,mjoin]
  have eq : ∀ i ∈ seeds,
      mass ((draw d seeds xs).map (fun f b => if b = a then i else f b))
        (fun f => fall B (k+1) (value (a::xs) w f)) =
      M (k+1) + w a i*((k+1)*B*M k) := by
    intro i hi
    rw [mapMass]
    have aux (f : A → I) :
        value (a::xs) w (fun b => if b = a then i else f b) = value xs w f + w a i := by
      simp only [value,mcons,ite_true]
      rw [Nat.add_comm]
      apply congrArg (· + w a i)
      exact list_congr fun b hb => by
        have h : b ≠ a := fun e => hn (e ▸ hb)
        simp [h]
    have h := hw i hi
    rcases (by omega : w a i = 0 ∨ w a i = 1) with hz|hz
    · simp only [aux,hz,Nat.zero_mul,Nat.add_zero]; rfl
    · simp only [aux,hz,Nat.one_mul,increment,mplus]
      rw [Nat.mul_comm ((k+1)*B) (M k)]
      apply congrArg (M (k+1) + ·)
      unfold M moment
      rw [← mscale]
      exact list_congr fun f _ => Nat.mul_comm _ _
  rw [list_congr eq,mplus,mconst,mscale]
  rfl


theorem bound (nd : xs.Nodup) (hw : ∀ a ∈ xs, ∀ i ∈ seeds, w a i ≤ 1) (k : Nat) :
    moment d seeds xs w k ≤ (draw d seeds xs).length*(total xs w seeds)^k := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [moment,draw,fall,value,total]
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have h := ih ht (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    cases k with
    | zero => simp [moment,fall,mconst]
    | succ k =>
      rw [expand hn (hw a List.mem_cons_self)]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (h (k+1)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h k))))
      have len : (draw d seeds (a::xs)).length = seeds.length*(draw d seeds xs).length := by
        rw [length_draw,length_draw,List.length_cons,Nat.pow_succ,Nat.mul_comm]
      rw [len,show total (a::xs) w seeds = total xs w seeds + mass seeds (w a) by
        rw [total,mcons,Nat.add_comm]; rfl]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ (tangent _ _ _))
      rw [Nat.mul_add]
      exact Nat.le_of_eq (by ac_rfl)

theorem tail (nd : xs.Nodup) (hw : ∀ a ∈ xs, ∀ i ∈ seeds, w a i ≤ 1)
    (hs : 0 < seeds.length) (hc : 0 < C) (hm : total xs w seeds ≤ C*seeds.length)
    (hj : 400*j ≤ C) :
    count (draw d seeds xs) (fun f => 11*C < 10*value xs w f)*2^j ≤
      (draw d seeds xs).length := by
  let K := 20*j
  let M := (C*seeds.length)^K
  have bp : 0 < 20^K*M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.mul_pos hc hs))
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [Nat.mul_assoc]
  apply Nat.le_trans (weighted (w := fun f =>
    20^K*fall seeds.length K (value xs w f)) (fun f _ h => tail_factor hj h))
  have h := Nat.mul_le_mul_left (20^K) (Nat.le_trans (bound (d := d) nd hw K)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm K)))
  rw [Nat.mul_comm (20^K),moment,← mscale] at h
  apply Nat.le_trans _ (Nat.le_trans h (Nat.le_of_eq (by unfold M; ac_rfl)))
  exact mono fun _ _ => Nat.le_of_eq (Nat.mul_comm _ _)
end Rounding
