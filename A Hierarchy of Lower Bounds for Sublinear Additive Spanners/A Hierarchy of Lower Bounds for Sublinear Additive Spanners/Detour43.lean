import Init
set_option autoImplicit false
namespace Detour43

def Adj (x y : Nat) := x+1=y ∨ y+1=x
def Between (x t y : Nat) := x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x

/-- Labels of the nested pieces along a simple path indexed 0,...,n.
At level d, outer ports are singleton pieces. The quotient of each
parent is simple and bipartite. Each crossing uses a unique bridge.
A vertex that enters a nonsingleton piece from outside is a port of it.
Its other incident path edge stays inside and leaves its singleton. -/
structure Trace (n : Nat) where
  tag : Nat → Nat → Nat
  link : Nat → Nat → Nat → Prop
  bottom : ∀ i j, i ≤ n → j ≤ n → tag 0 i = tag 0 j → i = j
  crossing : ∀ d i j, i ≤ n → j ≤ n → Adj i j → tag d i ≠ tag d j →
    link d (tag d i) (tag d j)
  triangle : ∀ d a b c, link d a b → link d a c → ¬link d b c
  unique : ∀ d i j, i < j → j < n → tag d i ≠ tag d (i+1) →
    tag d (i+1) = tag d j → tag d i ≠ tag d (j+1)
  port : ∀ d w x y z, w ≤ n → x ≤ n → y ≤ n → z ≤ n → Adj w x → Adj x z →
    w ≠ z → x ≠ y → tag (d+1) w ≠ tag (d+1) x → tag (d+1) x = tag (d+1) y →
    tag (d+1) x = tag (d+1) z ∧ tag d x ≠ tag d z ∧ tag d x ≠ tag d y

variable {n : Nat} (T : Trace n)

/-- A long edge has endpoints in distinct nonadjacent pieces of a
common parent. At the bottom, singleton pieces represent vertices. -/
def Long (x y : Nat) := ∃ d, T.tag (d+1) x = T.tag (d+1) y ∧
  T.tag d x ≠ T.tag d y ∧ ¬T.link d (T.tag d x) (T.tag d y)

/-- A subdivision of one path interval in order. The last two indices
are upper budgets for long hops and total steps respectively. -/
inductive Route : Nat → Nat → Nat → Nat → Prop
  | nil (x) : Route x x 0 0
  | edge {x y} : Adj x y → Route x y 0 1
  | jump {x y} : Long T x y → Route x y 1 1
  | flip {x y a p} : Route x y a p → Route y x a p
  | join {x y z a b p q} : Between x y z →
      Route x y a p → Route y z b q → Route x z (a+b) (p+q)
  | more {x y a b p q} : Route x y a p → a ≤ b → p ≤ q → Route x y b q

theorem peel (d : Nat) {w x y : Nat} (hw : w ≤ n) (hx : x ≤ n) (hy : y ≤ n)
    (step : Adj w x) (dir : Between w x y)
    (outer : T.tag d w ≠ T.tag d x) (target : T.tag d x = T.tag d y) :
    Route T x y 1 (d+1) := by
  induction d generalizing w x with
  | zero =>
    have eq := T.bottom x y hx hy target
    subst y
    exact .more (.nil _) (by decide) (by decide)
  | succ d ih =>
    by_cases eq : x = y
    · subst y
      exact .more (.nil _) (by decide) (by omega)
    obtain ⟨z,hz,adj,b,ne⟩ : ∃ z, z ≤ n ∧ Adj x z ∧ Between x z y ∧ w ≠ z := by
      unfold Adj at step
      unfold Between at dir
      by_cases h : x < y
      · exact ⟨x+1,by omega,Or.inl rfl,Or.inl ⟨by omega,by omega⟩,by omega⟩
      exact ⟨x-1,by omega,Or.inr (by omega),Or.inr ⟨by omega,by omega⟩,by omega⟩
    obtain ⟨up,c,t⟩ := T.port d w x y z hw hx hy hz step adj ne eq outer target
    by_cases e : T.tag d z = T.tag d y
    · have u := ih hx hz adj b c e
      exact .more (.join b (.edge adj) u) (by omega) (by omega)
    by_cases a : T.link d (T.tag d x) (T.tag d y)
    · have g : Long T z y :=
        ⟨d,up.symm.trans target,e,T.triangle d _ _ _ (T.crossing d x z hx hz adj c) a⟩
      exact .more (.join b (.edge adj) (.jump g)) (by omega) (by omega)
    exact .more (.jump ⟨d,target,t,a⟩) (by omega) (by omega)

theorem change_label {f : Nat → Nat} {s u : Nat} (h : s ≤ u) (diff : f s ≠ f u) :
    ∃ i, s ≤ i ∧ i < u ∧ f i = f s ∧ f i ≠ f (i+1) := by
  induction u with
  | zero => have : s = 0 := by omega
            exact False.elim (diff (congrArg f this))
  | succ u ih =>
    have l : s ≤ u := by
      by_cases b : s = u+1
      · exact False.elim (diff (congrArg f b))
      omega
    by_cases eq : f s = f u
    · exact ⟨u,l,by omega,eq.symm,fun e => diff (eq.trans e)⟩
    obtain ⟨i,p,q,g,c⟩ := ih l eq
    exact ⟨i,p,by omega,g,c⟩

/-- Two inserted long hops suffice. The entire path may leave and
reenter the smallest copy containing its two endpoints. -/
theorem compress (k : Nat) (top : ∀ j ≤ n, T.tag k 0 = T.tag k j) :
    Route T 0 n 2 (2*k+1) := by
  induction k with
  | zero =>
    have eq := T.bottom 0 n (Nat.zero_le _) (Nat.le_refl _) (top n (Nat.le_refl _))
    subst n
    exact .more (.nil _) (by decide) (by decide)
  | succ d ih =>
    by_cases same : ∀ j ≤ n, T.tag d 0 = T.tag d j
    · exact .more (ih same) (by omega) (by omega)
    have ex : ∃ j, j ≤ n ∧ T.tag d 0 ≠ T.tag d j := by
      apply Classical.byContradiction
      intro g
      exact same fun j h => Classical.byContradiction fun a => g ⟨j,h,a⟩
    obtain ⟨j,hj,ne⟩ := ex
    obtain ⟨i,_,lt,a,c⟩ := change_label (Nat.zero_le j) ne
    have left := peel T d (by omega : i+1 ≤ n) (by omega : i ≤ n)
      (Nat.zero_le n) (Or.inr rfl) (Or.inr ⟨Nat.zero_le i,by omega⟩) (Ne.symm c) a
    have h : T.link d (T.tag d 0) (T.tag d (i+1)) := by
      rw [← a]
      exact T.crossing d _ _ (by omega) (by omega) (Or.inl rfl) c
    have front : Route T 0 (i+1) 1 (d+2) :=
      .more (.join (Or.inl ⟨Nat.zero_le _,by omega⟩) (.flip left) (.edge (Or.inl rfl)))
        (by omega) (by omega)
    have mid : Between 0 (i+1) n := Or.inl ⟨Nat.zero_le _,by omega⟩
    by_cases dest : T.tag d (i+1) = T.tag d n
    · have right := peel T d (by omega : i ≤ n) (by omega : i+1 ≤ n) (Nat.le_refl _)
        (Or.inl rfl) (Or.inl ⟨by omega,by omega⟩) c dest
      exact .more (.join mid front right) (by omega) (by omega)
    by_cases loop : T.tag d 0 = T.tag d n
    · obtain ⟨u,v,w,b,g⟩ := change_label (by omega : i+1 ≤ n) dest
      have f := T.unique d i u (by omega) w c b.symm
      have t := T.crossing d u (u+1) (by omega) w (Or.inl rfl) g
      have r := T.crossing d (i+1) i (by omega) (by omega) (Or.inr rfl) (Ne.symm c)
      rw [b] at t
      have z := T.triangle d _ _ _ r t
      have y := T.triangle d _ _ _ t r
      rw [a] at z y f
      have p : Long T 0 (u+1) := ⟨d,top _ w,f,z⟩
      have q : Long T (u+1) n := by
        refine ⟨d,(top _ w).symm.trans (top _ (Nat.le_refl _)),?_,?_⟩
        · rw [← loop];exact Ne.symm f
        · rw [← loop];exact y
      exact .more (.join (Or.inl ⟨Nat.zero_le _,w⟩) (.jump p) (.jump q))
        (by omega) (by omega)
    by_cases e : T.link d (T.tag d 0) (T.tag d n)
    · have p : Long T (i+1) n :=
        ⟨d,(top _ (by omega)).symm.trans (top _ (Nat.le_refl _)),dest,T.triangle d _ _ _ h e⟩
      exact .more (.join mid front (.jump p)) (by omega) (by omega)
    exact .more (.jump ⟨d,top _ (Nat.le_refl _),loop,e⟩) (by omega) (by omega)
end Detour43
