import Mathlib.Tactic.Ring
import LocalError.Score
import LocalError.Window

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s i j t a b x : V}
    {H K : Finset (Sym2 V)} {W ε : ℝ}

theorem Light.mono {d : ℕ} (h : N.Light d H) (inc : H ⊆ K) : N.Light d K := by
  intro s t a ha
  obtain ⟨A,hA,g⟩ := h s t a (fun e => ha (inc e))
  exact ⟨A,hA,fun x hx => ⟨(g x hx).1,inc (g x hx).2.1,(g x hx).2.2⟩⟩

theorem Uses.mono {p : N.G.Walk s t} (h : Uses H p) (inc : H ⊆ K) : Uses K p :=
  fun e he => inc (h e he)

theorem Uses.reverse {p : N.G.Walk s t} (h : Uses H p) : Uses H p.reverse :=
  fun e he => h e (by simpa using he)

variable [DecidableEq V]

omit [DecidableEq V] in
theorem triple (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hs : N.Short (l.append (p.append r)))
    (hl : Uses H l) (hp : Uses K p) (hr : Uses H r) (inc : H ⊆ K)
    (ha : N.Attached H l a W) (hx : N.Attached H p x W) (hb : N.Attached H r b W)
    (bad : ¬N.Route H s t (N.cost (l.append (p.append r)) + (6+ε)*W)) :
    N.Close K a x (4*W) ∧ N.Close K b x (4*W) ∧
      (N.Drop H K a x (ε*W/2) ∨ N.Drop H K b x (ε*W/2)) := by
  obtain ⟨u,f,g,rfl,au,eu,wu⟩ := ha
  obtain ⟨y,h,z,rfl,ax,ex,wx⟩ := hx
  obtain ⟨v,c,d,rfl,bv,ev,wv⟩ := hb
  obtain ⟨hf,hg⟩ := (uses_append _ _).mp hl
  obtain ⟨hh,hz⟩ := (uses_append _ _).mp hp
  obtain ⟨hc,hd⟩ := (uses_append _ _).mp hr
  let U : N.Stage H K s u y v t a x b W W :=
    { l := f, p := g.append h, q := z.append c, r := d
      short := by simpa only [Walk.append_assoc] using hs
      left := hf, right := hd, inc := inc
      midL := (uses_append _ _).mpr ⟨hg.mono inc,hh⟩
      midR := (uses_append _ _).mpr ⟨hz,hc.mono inc⟩
      first := (step au eu).weaken wu
      last := (step bv ev).weaken wv
      middle := (step ax ex).weaken wx }
  apply U.lemma3
  simpa only [Stage.length,U,cost_append,add_assoc] using bad

omit [DecidableEq V] in
theorem Attached.mono {p : N.G.Walk s t} (h : N.Attached H p a W) (inc : H ⊆ K) :
    N.Attached K p a W := by
  obtain ⟨y,l,r,h1,h2,h3,h4⟩ := h
  exact ⟨y,l,r,h1,h2,inc h3,h4⟩

variable [Fintype V] {L d m : ℕ}

theorem charge (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hs : N.Short (l.append (p.append r)))
    (hl : Uses H l) (hp : Uses K p) (hr : Uses H r) (inc : H ⊆ K)
    (D : N.Light d H) (hw : ∀ e ∈ p.edges, N.w e ≤ W)
    (A B : Finset V) (hA : d*(m+1) ≤ 12*A.card) (hB : d*(m+1) ≤ 12*B.card)
    (ha : ∀ a ∈ A, N.Attached H l a W) (hb : ∀ b ∈ B, N.Attached H r b W)
    (he : 0 ≤ ε) (hw0 : 0 ≤ W) (hL : 8 ≤ L*ε)
    (bad : ¬N.Route H s t (N.cost (l.append (p.append r)) + (6+ε)*W)) :
    72*N.score H L ε W + (d^2*(m+1))*missing H p ≤ 72*N.score K L ε W := by
  obtain ⟨X,hX,hx⟩ := attached_count D p (Short.left p r (Short.right l _ hs)) hw
  have hg : N.score H L ε W + X.card*min A.card B.card ≤ N.score K L ε W := by
    apply score_gain inc he hw0 hL
    intro x h
    have both (a) (h1 : a ∈ A) (b) (h2 : b ∈ B) :=
      triple l p r hs hl hp hr inc (ha a h1) (hx x h) (hb b h2) bad
    by_cases hm : ∀ a ∈ A, N.Close K a x (4*W) ∧ N.Drop H K a x (ε*W/2)
    · exact ⟨A,min_le_left _ _,hm⟩
    obtain ⟨a,h1,h2⟩ := by
      push Not at hm
      exact hm
    refine ⟨B,min_le_right _ _,?_⟩
    intro b hb'
    obtain ⟨h3,h4,h5⟩ := both a h1 b hb'
    exact ⟨h4,h5.resolve_left (h2 h3)⟩
  have hu : d*(m+1) ≤ 12 * min A.card B.card := by omega
  have h1 := Nat.mul_le_mul hX hu
  rw [show d*missing H p*(d*(m+1)) = (d^2*(m+1))*missing H p by ring,
      show 6*X.card*(12*min A.card B.card) = 72*(X.card*min A.card B.card) by ring] at h1
  omega

end LocalError.Network
