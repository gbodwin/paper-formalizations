prelude
import PathUnion
namespace LocalGraph
open JointCover Fabric Mixing
variable {U F : Type} [DecidableEq F] [DecidableEq U] {n b k L C N : Nat}
  {f : State n} {G H : List F} {phys : F → U × U} {v : V n → U}
  {p : E n → List F}

def Host (phys : F → U × U) (v : V n → U) (G : List F) (W L C : Nat) :=
  ∀ (A : Type) [DecidableEq A] (ends : A → V n × V n) (D : List A), D.Nodup →
    Demand ends D W → ∃ r, Embeds (Pad.via v ends) phys D G L C r

structure Quality (phys : F → U × U) (v : V n → U) (G H : List F)
    (W L C : Nat) : Prop where
  sub : H ⊆ G
  simple : H.Nodup
  size : H.length ≤ n*W*L
  degree : ∀ x, W ≤ 17*(load phys H (v x)*C)
  diameter : ∀ x y, Active phys v H x → Active phys v H y → AtMost phys H (4*L) (x,y)
  route : Host phys v H W (4*L) (C*congestion n)

theorem quality (w : Window n b k) (h : Rich f b k)
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (he : Mapped phys v G f L C p) :
    Quality phys v G (union G f p) (width b k) L C := by
  refine ⟨List.filter_sublist.subset,nd.filter _,union_size nd he h,?_,
    fun _ _ => diameter he h w.kp,?_⟩
  · intro x
    apply Nat.le_trans _ (Nat.mul_le_mul_left 17 (minimum he h inj x))
    have hm := Nat.le_mul_of_pos_left k w.bp
    unfold width
    rw [Nat.mul_assoc]; omega
  · intro A _ ends D hn hd
    obtain ⟨r,hr⟩ := all_demands w h A ends D hn hd
    exact ⟨_,transport he hr⟩

def Fits (f : State n) (W : Nat) := ∀ x, load id (graph f) x ≤ W
theorem fits (h : Rich f b k) : Fits f (width b k) := fun x => by rw [valence]; exact h.few _

omit [DecidableEq U] in
theorem embed (host : Host phys v G (width b k) L C) (h : Fits f (width b k)) :
    ∃ p, Mapped phys v G f L C p := by
  apply host _ id _ (simple f)
  intro t x
  apply Nat.le_trans _ (h x)
  apply mono
  intro a _
  cases t <;> simp [hit,incident] <;> split <;> simp_all

def Algorithm (phys : F → U × U) (v : V n → U) (G : List F) (W L C : Nat)
    (out : State n → List F) :=
  ∀ f, Fits f W → ∃ p, Mapped phys v G f L C p ∧ out f = union G f p

omit [DecidableEq U] in
theorem possible (host : Host phys v G (width b k) L C) :
    ∃ out, Algorithm phys v G (width b k) L C out := by
  classical
  have h (f : State n) : ∃ p, Fits f (width b k) → Mapped phys v G f L C p := by
    by_cases hp : Fits f (width b k)
    · obtain ⟨p,h⟩ := embed host hp
      exact ⟨p,fun _ => h⟩
    · exact ⟨fun _ => [],fun t => False.elim (hp t)⟩
  exact ⟨fun f => union G f (Classical.choose (h f)),fun f hf =>
    ⟨_,Classical.choose_spec (h f) hf,rfl⟩⟩

theorem global_bound (w : Window n b k) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k) :
    Lottery.safe (samples n b) (fun f => Rich f b k) (N^6) := by
  have hN : 0 < N := by have := w.low; omega
  refine ⟨by rw [samples,Coins.size w.bp]; exact Nat.pow_pos w.bp,?_⟩
  have h : N^6*(n*n+n+n) ≤ 2^k :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul hn hn) hn) hn)) (mass_bound hk)
  apply Nat.le_of_mul_le_mul_right (c := n*n+n+n) _ (by have := w.low; omega)
  rw [Nat.mul_assoc,Nat.mul_comm (samples _ _).length]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (simultaneous w)

theorem theorem_5_4 (w : Window n b k) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k)
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (host : Host phys v G (width b k) L C) :
    (∃ out, Algorithm phys v G (width b k) L C out) ∧
    ∀ out, Algorithm phys v G (width b k) L C out →
      Lottery.safe ((samples n b).map out)
        (fun H => Quality phys v G H (width b k) L C) (N^6) := by
  refine ⟨possible host,?_⟩
  intro out ho
  apply (global_bound w hn hk).map
  intro f h
  obtain ⟨p,hp,eq⟩ := ho f (fits h)
  rw [eq]
  exact quality w h nd inj hp
end LocalGraph
