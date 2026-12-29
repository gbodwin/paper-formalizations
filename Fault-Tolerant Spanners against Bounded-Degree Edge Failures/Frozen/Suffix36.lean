prelude
import Stack36
/-! Convert suffix-length counters (largest remaining hop count first)
into aligned rows. Late injections are computed, never supplied as paths. -/
namespace Flow36
open JointCover Host Fabric
variable {V E : Type} [DecidableEq V]

def launch (x : V) (f : V → Nat) (r : Row V E) := side Arc.src r x - f x

def Suffix (phys : E → V × V) (G : List E) (x : V) (out : V → Nat) :
    Table V E → (V → Nat) → Nat → Prop
  | [],f,k => k = 0 ∧ f = out
  | r::T,f,k =>
    let b := launch x f r
    b ≤ k ∧ side Arc.src r = Plus f (delta x b) ∧ Good phys G r ∧
      Suffix phys G x out T (side Arc.dst r) (k-b)

def hold (x : V) (q : Nat) (r : Row V E) : Row V E :=
  if q = 0 then r else (⟨x,x,none⟩,q)::r

def align (x : V) : Table V E → (V → Nat) → Nat → Table V E
  | [],_,_ => []
  | r::T,f,k =>
    let z := k - launch x f r
    hold x z r :: align x T (side Arc.dst r) z

variable {phys : E → V × V} {G : List E} {x : V}
  {f out : V → Nat} {k : Nat} {T : Table V E}

theorem holdings (x : V) (q : Nat) (r : Row V E)
    (s : Arc V E → V) (hs : s ⟨x,x,none⟩ = x) :
    side s (hold x q r) = Plus (side s r) (delta x q) := by
  funext v
  rw [hold]
  split
  next h => simp [Plus,delta,h]
  next => simp [side,sum,hs,Plus,delta,Nat.add_comm]

theorem align_ok (hs : Suffix phys G x out T f k) :
    Balance phys G out (align x T f k) (Plus f (delta x k)) ∧
    (align x T f k).length = T.length ∧ cells (align x T f k) ≤ cells T + T.length ∧
    ∀ w : Nat → Arc V E → Nat, (∀ i, w i ⟨x,x,none⟩ = 0) → bill (align x T f k) w = bill T w := by
  induction T generalizing f k with
  | nil =>
    rw [Suffix] at hs
    obtain ⟨rfl,rfl⟩ := hs
    refine ⟨?_,rfl,Nat.le_refl _,fun _ _ => rfl⟩
    rw [align,Balance]
    funext v;simp [Plus,delta]
  | cons r T ih =>
    rw [Suffix] at hs
    obtain ⟨hk,hr,hg,ht⟩ := hs
    obtain ⟨hb,hl,hn,hw⟩ := ih ht
    rw [align]
    simp only [Balance,List.length_cons,hl]
    refine ⟨⟨?_,?_,?_⟩,True.intro,?_,?_⟩
    · rw [holdings x _ _ Arc.src rfl,hr]
      funext v
      unfold Plus delta
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hk]
    · intro a ha h
      rw [hold] at ha
      split at ha
      · exact hg _ ha h
      · rcases List.mem_cons.mp ha with rfl|ha
        · rfl
        · exact hg _ ha h
    · rw [holdings x _ _ Arc.dst rfl]
      exact hb
    · simp only [cells,mcons] at hn ⊢
      unfold hold
      split
      · omega
      · rw [List.length_cons];omega
    · intro w zero
      rw [bill,bill,hw _ (fun i => zero (i+1))]
      unfold hold
      split
      · rfl
      · simp [sum,zero]

variable {A : Type} [DecidableEq E] {ends : A → V × V} {xs : List A} {D R : A → Nat}
  {F : A → Table V E} {L c B : Nat}

def padded (ends : A → V × V) (R : A → Nat) (F : A → Table V E) (a : A) :=
  align (ends a).1 (F a) (fun _ => 0) (R a)

theorem fromSuffix
    (nd : xs.Nodup) (active : ∀ a ∈ xs, 0 < D a) (hb : 0 < B)
    (limit : ∀ a ∈ xs, R a ≤ D a * B) (len : ∀ a ∈ xs, (F a).length ≤ L)
    (suff : ∀ a ∈ xs, Suffix phys G (ends a).1 (delta (ends a).2 (R a)) (F a)
      (fun _ => 0) (R a))
    (cap : ∀ e ∈ G, mass xs (fun a => bill (F a) (fun _ => cost e)) ≤ c*B) :
    Data ends phys xs D G L c B R (padded ends R F) := by
  refine ⟨nd,active,hb,limit,?_,?_,?_⟩
  · intro a ha
    rw [padded,(align_ok (suff a ha)).2.1]
    exact len a ha
  · intro a ha
    have h := (align_ok (suff a ha)).1
    have eq : Plus (fun _ => 0) (delta (ends a).1 (R a)) = delta (ends a).1 (R a) := by
      funext v;simp [Plus]
    rw [eq] at h
    exact h
  · intro e he
    apply Nat.le_trans _ (cap e he)
    exact Nat.le_of_eq (list_congr (fun a ha =>
      (align_ok (suff a ha)).2.2.2 (fun _ => cost e) (fun _ => rfl)))
end Flow36
