import Cost.Level
namespace Directed.Serial
open Fair Online
variable {X Y : Type} {v w k r : ℕ} {s t : Runner X} {f g : X → Runner Y}

def rest (p : Result X) := ((p.map Prod.snd).getD []).length
structure Refines (v k : ℕ) (u z : Runner X) : Prop where
  eq : ∀ a, (u a).2 = (z a).2
  suffix : ∀ a, rest (u a).2 ≤ a.length
  money : ∀ a, (u a).1 + v*rest (u a).2 ≤ k + v*a.length

theorem finish (x : X) (v k : ℕ) : Refines v k (done x) (done x) := by
  exact ⟨fun _ => rfl,fun _ => le_rfl,fun a => by simp [done,rest]⟩

theorem paid {p : Panel X} {c : Code X} {m : ℕ}
    (h : bounded m p ∧ decode p = c) :
    Refines (2*m+3) 0 (sampler p) (sample c) := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨fun a => (read_bound b a).1,?_,?_⟩
  · intro a; unfold sampler; rw [(read_bound b a).1]
    exact (pull_read a _).2.2
  intro a
  obtain ⟨eq,fee⟩ := read_bound b a
  obtain ⟨_,u,n⟩ := pull_read a (decode p)
  unfold sampler
  rw [eq,zero_add]
  apply (Nat.add_le_add_right fee _).trans
  rw [← u,← Nat.mul_add,used,rest,Nat.sub_add_cancel n]

theorem Refines.charge (h : Refines v k s t) (e : w ≤ r) (q : ℕ) :
    Refines v (r+k) (tick w s) (tick q t) := by
  refine ⟨h.eq,h.suffix,fun a => ?_⟩
  simp only [tick,Nat.add_assoc]
  exact Nat.add_le_add e (h.money a)

theorem Refines.thenDo (h : Refines v k s t) (j : ∀ x, Refines v r (f x) (g x)) :
    Refines v (k+r) (Online.chain s f) (Online.chain t g) := by
  constructor
  · intro a
    simp only [Online.chain,← h.eq]
    cases (s a).2 with
    | none => rfl
    | some p => exact (j p.1).eq p.2
  · intro a
    have d := h.suffix a
    simp only [Online.chain]
    cases e : (s a).2 with
    | none => exact Nat.zero_le _
    | some p =>
      rw [e] at d
      exact ((j p.1).suffix p.2).trans d
  intro a
  have d := h.money a
  simp only [Online.chain]
  cases e : (s a).2 with
  | none => rw [e] at d; exact d.trans (Nat.add_le_add_right (Nat.le_add_right ..) _)
  | some p =>
    rw [e] at d
    change _ + v*p.2.length ≤ _ at d
    have y := (j p.1).money p.2
    simp only
    omega

theorem sampled {p : Panel X} {c : Code X} {m : ℕ}
    (h : bounded m p ∧ decode p = c) (j : ∀ x, Refines (2*m+3) r (f x) (g x)) :
    Refines (2*m+3) r (Online.chain (sampler p) f) (Online.chain (sample c) g) := by
  simpa using (paid h).thenDo j
end Directed.Serial
