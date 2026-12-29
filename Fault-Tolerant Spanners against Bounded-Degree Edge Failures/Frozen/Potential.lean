prelude
import Paper
import Init.Data.List.Perm
/-! A vertex potential that pays for separating short pairs by edge deletions. -/
namespace Host
open JointCover Fabric
variable {V E X : Type} {phys : E → V × V} {G H : List E} {vs : List V}
    {x y z : V} {h k m j r s : Nat}

theorem stay (phys : E → V × V) (G : List E) (r : Nat) (x : V) :
    AtMost phys G r (x,x) := ⟨[],.stay _,Nat.zero_le _,by simp⟩

theorem rev (a : AtMost phys G r (x,y)) : AtMost phys G r (y,x) := by
  obtain ⟨p,ht,hl,hs⟩ := a
  exact ⟨p,.flip ht,hl,hs⟩

theorem chain (a : AtMost phys G r (x,y)) (b : AtMost phys G s (y,z))
    (bound : r+s ≤ h) : AtMost phys G h (x,z) := by
  obtain ⟨p,hp,hl,hs⟩ := a
  obtain ⟨q,hq,hm,ht⟩ := b
  exact ⟨p++q,.join hp hq,by rw [List.length_append]; omega,
    fun e he => (List.mem_append.mp he).elim (hs e) (ht e)⟩

theorem enlarge {uv : V × V} (sub : H ⊆ G) (le : r ≤ s)
    (a : AtMost phys H r uv) : AtMost phys G s uv := by
  obtain ⟨p,hp,hl,hs⟩ := a
  exact ⟨p,hp,Nat.le_trans hl le,fun e he => sub (hs e he)⟩

theorem permMass {l r : List X} (hp : l.Perm r) (w : X → Nat) :
    mass l w = mass r w := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [mcons,mcons,ih]
  | swap x y t => simp only [mcons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem delta {l : List X} {f g : X → Nat} (h : ∀ i, g i ≤ f i) :
    mass l (fun i => f i - g i) = mass l f - mass l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have := h x
    have ht : mass xs g ≤ mass xs f := mono (fun i _ => h i)
    rw [mcons,mcons,mcons,ih]
    omega

theorem weight_drop {l : List X} {f g : X → Nat} (h : ∀ i, g i ≤ f i)
    {i : X} (hi : i ∈ l) : f i - g i ≤ mass l f - mass l g := by
  rw [← delta h]
  exact summand hi (fun j => f j - g j)

noncomputable section

def bit (p : Prop) : Nat := by classical exact if p then 1 else 0
theorem yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
theorem no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]
theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases a : p
  · rw [yes a,yes (h a)]; exact Nat.le_refl _
  · rw [no a]; exact Nat.zero_le _

def ball (phys : E → V × V) (G : List E) (vs : List V) (r : Nat) (x : V) :=
  mass vs (fun z => bit (AtMost phys G r (x,z)))

theorem ball_mono (sub : H ⊆ G) :
    ball phys H vs r x ≤ ball phys G vs r x :=
  mono fun _ _ => bit_le (enlarge sub (Nat.le_refl _))

theorem ball_size : ball phys G vs r x ≤ vs.length := by
  calc
    _ ≤ mass vs (fun _ => 1) := by
      apply mono
      intro z _
      unfold bit; split <;> decide
    _ = _ := by simp [mconst]

theorem ball_pos (hx : x ∈ vs) : 1 ≤ ball phys G vs r x := by
  have a := summand hx (fun z => bit (AtMost phys G r (x,z)))
  rw [yes (stay _ _ _ _)] at a
  exact a

/-- Before a cut, both larger balls contain both smaller balls.
After separation a vertex can remain in at most one of the larger balls. -/
theorem point_loss (near : AtMost phys G h (x,y))
    (far : ¬ AtMost phys H (s+s) (x,y)) (hrs : s = r+h) (z : V) :
    bit (AtMost phys G r (x,z)) + bit (AtMost phys G r (y,z)) ≤
    2*((bit (AtMost phys G s (x,z)) - bit (AtMost phys H s (x,z))) +
       (bit (AtMost phys G s (y,z)) - bit (AtMost phys H s (y,z)))) := by
  by_cases hx : AtMost phys G r (x,z) ∨ AtMost phys G r (y,z)
  · have hxy : AtMost phys G s (x,z) ∧ AtMost phys G s (y,z) := by
      rcases hx with u|u
      · exact ⟨enlarge (fun _ h' => h') (by omega) u,chain (rev near) u (by omega)⟩
      · exact ⟨chain near u (by omega),enlarge (fun _ h' => h') (by omega) u⟩
    rw [yes hxy.1,yes hxy.2]
    have hd : ¬ (AtMost phys H s (x,z) ∧ AtMost phys H s (y,z)) :=
      fun h' => far (chain h'.1 (rev h'.2) (Nat.le_refl _))
    unfold bit
    split <;> split <;> split <;> first | omega | (split <;> first | omega | exact False.elim (hd ⟨by assumption,by assumption⟩))
  · rw [no (fun h' => hx (.inl h')),no (fun h' => hx (.inr h'))]
    exact Nat.zero_le _


theorem balls_loss (sub : H ⊆ G) (near : AtMost phys G h (x,y))
    (far : ¬ AtMost phys H (s+s) (x,y)) (hrs : s = r+h) :
    ball phys G vs r x + ball phys G vs r y ≤
      ((ball phys G vs s x - ball phys H vs s x) +
       (ball phys G vs s y - ball phys H vs s y))*2 := by
  unfold ball
  have hle (a z : V) : bit (AtMost phys H s (a,z)) ≤ bit (AtMost phys G s (a,z)) :=
    bit_le (enlarge sub (Nat.le_refl _))
  rw [← mplus,← delta (hle x),← delta (hle y),← mplus,← mscale]
  apply mono
  intro z _
  rw [Nat.mul_comm]
  exact point_loss near far hrs z

theorem slow (a : Nat → Nat) (hk : 0 < k) (h0 : 2 ≤ a 0)
    (hl : a k ≤ 2*m^k) : ∃ j, j < k ∧ a (j+1) ≤ a j*m := by
  apply Classical.byContradiction
  intro no'
  have step : ∀ j, j < k → a j*m < a (j+1) := fun i hi =>
    Nat.lt_of_not_ge (fun h' => no' ⟨i,hi,h'⟩)
  have lower : ∀ i, i ≤ k → 2*m^i ≤ a i := by
    intro i
    induction i with
    | zero => simpa using (fun _ : 0 ≤ k => h0)
    | succ i ih =>
      intro hi
      rw [Nat.pow_succ,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right m (ih (by omega))) (Nat.le_of_lt (step i hi))
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hl
    exact Nat.not_le_of_lt (step k (by omega))
      (Nat.le_trans hl (Nat.mul_le_mul_right m (lower k (by omega))))

theorem threshold {n : Nat} (hn : 0 < n) (hm : 0 < m) (h : n ≤ m^k) :
    ∃ i, i ≤ k ∧ n ≤ m^i ∧ m^i ≤ n*m := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,h,by rw [Nat.pow_zero]; exact Nat.mul_pos hn hm⟩
  | succ k ih =>
    by_cases hl : n ≤ m^k
    · obtain ⟨i,a,b,c⟩ := ih hl
      exact ⟨i,Nat.le_succ_of_le a,b,c⟩
    · refine ⟨k+1,Nat.le_refl _,h,?_⟩
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right m (Nat.le_of_not_ge hl)

def piece (m k a i : Nat) := min a (m^i)*m^(k-i)
def scaled (m k a : Nat) := mass (List.range (k+1)) (piece m k a)
def value (phys : E → V × V) (G : List E) (vs : List V) (h m k : Nat) (x : V) :=
  mass (List.range (k+1)) (fun j => scaled m k (ball phys G vs (j*h) x))
def potential (phys : E → V × V) (G : List E) (vs : List V) (h m k : Nat) :=
  mass vs (value phys G vs h m k)

theorem piece_le {a b : Nat} (hab : b ≤ a) (i : Nat) : piece m k b i ≤ piece m k a i :=
  Nat.mul_le_mul_right _ (by omega)

theorem scaled_le {a b : Nat} (hab : b ≤ a) : scaled m k b ≤ scaled m k a :=
  mono (fun i _ => piece_le hab i)

theorem value_le (sub : H ⊆ G) (x : V) :
    value phys H vs h m k x ≤ value phys G vs h m k x :=
  mono (fun _ _ => scaled_le (ball_mono sub))

theorem bounded :
    potential phys G vs h m k ≤ vs.length*((k+1)*((k+1)*m^k)) := by
  have cap (n : Nat) : scaled m k n ≤ (k+1)*m^k := by
    calc
      _ ≤ mass (List.range (k+1)) (fun _ => m^k) := by
        apply mono
        intro i hi
        have hik := Nat.le_of_lt_succ (List.mem_range.mp hi)
        unfold piece
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
          (Nat.le_of_eq (by rw [Nat.mul_comm,Nat.pow_sub_mul_pow m hik]))
      _ = _ := by simp [mconst]
  apply Nat.le_trans _ (Nat.le_of_eq (mconst vs _))
  apply mono
  intro v _
  calc
    _ ≤ mass (List.range (k+1)) (fun _ => (k+1)*m^k) := mono (fun _ _ => cap _)
    _ = _ := by simp [mconst]


theorem paid {a b : Nat} (hpos : 0 < a) (hm : 0 < m) (hmax : a ≤ m^k)
    (hb : b ≤ a) (hl : a ≤ (a-b)*(2*m)) :
    m^k ≤ (scaled m k a - scaled m k b)*(2*m*m) := by
  obtain ⟨i,hi,lo,up⟩ := threshold hpos hm hmax
  have h1 := weight_drop (piece_le (m := m) (k := k) hb)
    (l := List.range (k+1)) (i := i) (List.mem_range.mpr (by omega))
  change piece _ _ _ _ - piece _ _ _ _ ≤ scaled _ _ _ - scaled _ _ _ at h1
  unfold piece at h1
  rw [Nat.min_eq_left lo,Nat.min_eq_left (Nat.le_trans hb lo),← Nat.sub_mul] at h1
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h1)
  have h2 := Nat.mul_le_mul_right (m^(k-i)) (Nat.le_trans up (Nat.mul_le_mul_right m hl))
  rw [Nat.mul_comm (m^i),Nat.pow_sub_mul_pow _ hi] at h2
  exact Nat.le_trans h2 (Nat.le_of_eq (by ac_rfl))

def span (h k : Nat) := k*h+k*h

theorem separation (sub : H ⊆ G) (hv : ∀ v, v ∈ vs) (hm : 0 < m) (hk : 0 < k)
    (hs : vs.length ≤ m^k) (near : AtMost phys G h (x,y))
    (far : ¬ AtMost phys H (span h k) (x,y)) :
    m^k ≤ ((value phys G vs h m k x - value phys H vs h m k x) +
      (value phys G vs h m k y - value phys H vs h m k y))*(2*m*m) := by
  let a := fun j => ball phys G vs (j*h) x + ball phys G vs (j*h) y
  have h0 : 2 ≤ a 0 := Nat.add_le_add (ball_pos (hv x)) (ball_pos (hv y))
  have hmax : a k ≤ 2*m^k := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (Nat.le_trans ball_size hs) (Nat.le_trans ball_size hs)
  obtain ⟨j,hj,hslow⟩ := slow a hk h0 hmax
  let s := (j+1)*h
  have hr : s ≤ k*h := Nat.mul_le_mul_right _ hj
  have hsep : ¬ AtMost phys H (s+s) (x,y) := fun hw =>
    far (enlarge (fun _ he => he) (Nat.add_le_add hr hr) hw)
  have hdrop := balls_loss (vs := vs) sub near hsep (show s = j*h+h by exact Nat.succ_mul _ _)
  let old := ball phys G vs s
  let new := ball phys H vs s
  have hsum : old x + old y ≤ (old x-new x)*(2*m) + (old y-new y)*(2*m) := by
    rw [← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.le_trans hslow (Nat.mul_le_mul_right _ hdrop)
  have one (v : V) (hvprop : old v ≤ (old v-new v)*(2*m)) :
      m^k ≤ (value phys G vs h m k v - value phys H vs h m k v)*(2*m*m) := by
    have hv' := paid (ball_pos (hv v)) hm (Nat.le_trans ball_size hs) (ball_mono sub) hvprop
    exact Nat.le_trans hv' (Nat.mul_le_mul_right _
      (weight_drop (fun i => scaled_le (m := m) (k := k) (ball_mono (phys := phys) (vs := vs)
        (x := v) (r := i*h) sub)) (i := j+1) (List.mem_range.mpr (by omega))))
  by_cases hx : old x ≤ (old x-new x)*(2*m)
  · exact Nat.le_trans (one x hx) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · exact Nat.le_trans (one y (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
end
end Host

