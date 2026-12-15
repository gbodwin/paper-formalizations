import OnlineReachabilityPreservers.WillowLinks

/-! One block number handles both possible roles of a split path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

def Fork (src rows : Family n p) (W : ℕ) (i : Fin p) (z : Fin n) :=
  (∃ a, Start rows i z a true) ∧ (∃ d, Link rows i z d false) ∧
  ∃ x y, Link rows i z x true ∧ Start rows i z y false ∧
    block src W i x < block src W i y

def Kind (src rows : Family n p) (W : ℕ) (i : Fin p) (z : Fin n) (k : Fin 4) :=
  (k = 0 ∧ ¬ ∃ a, Start rows i z a true) ∨
  (k = 1 ∧ ¬ ∃ d, Link rows i z d false) ∨
  (k = 2 ∧ ¬ ∃ y, Start rows i z y false) ∨
  (k = 3 ∧ (∃ y, Start rows i z y false) ∧
    ∀ x y, Link rows i z x true → Start rows i z y false → block src W i y ≤ block src W i x)

theorem classify (h : ¬ Fork src rows W i z) : ∃ k, Kind src rows W i z k := by
  by_cases ha : ∃ a, Start rows i z a true
  · by_cases hd : ∃ d, Link rows i z d false
    · by_cases e : ∃ y, Start rows i z y false
      · exact ⟨3,.inr (.inr (.inr ⟨rfl,e,fun u v l a =>
          le_of_not_gt fun lt => h ⟨ha,hd,u,v,l,a,lt⟩⟩))⟩
      exact ⟨2,.inr (.inr (.inl ⟨rfl,e⟩))⟩
    exact ⟨1,.inr (.inl ⟨rfl,hd⟩)⟩
  exact ⟨0,.inl ⟨rfl,ha⟩⟩

def mode (k : Fin 4) := decide (k = 1 ∨ k = 2)

noncomputable def pivot (src rows : Family n p) (W : ℕ) (i : Fin p) (z : Fin n) (k : Fin 4) :=
  (univ.filter fun a => Start rows i z a (mode k)).sup (block src W i)

theorem pivot_le (src rows : Family n p) (W : ℕ) (i : Fin p) (z : Fin n) (k : Fin 4) :
    pivot src rows W i z k ≤ (src i).length/W :=
  Finset.sup_le fun _ _ => Nat.div_le_div_right List.idxOf_le_length

theorem bracket (s : Sound rows) (nd : (src i).Nodup) (sub : (rows i).Sublist (src i))
    {u k b} (ka : Kind src rows W i z k) (kl : Kind src rows W i u k)
    (a : Start rows i z y b) (l : Link rows i u x b) :
    block src W i y ≤ pivot src rows W i z k ∧ pivot src rows W i u k ≤ block src W i x := by
  have cmp {v t w c} (h : Start rows i v t c) (g : Link rows i v w c) :
      block src W i t ≤ block src W i w := lift_le nd sub h.on g.1 (ordered s h g)
  have hit {v t} (h : Start rows i v t (mode k)) :
      block src W i t ≤ pivot src rows W i v k :=
    le_sup (f := block src W i) (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases e : b = mode k
  · subst b
    exact ⟨hit a,Finset.sup_le fun _ h => cmp (mem_filter.mp h).2 l⟩
  rcases ka with ⟨rfl,h⟩ | ⟨rfl,_⟩ | ⟨rfl,h⟩ | ⟨rfl,⟨t,d⟩,_⟩
  · cases b
    · exact (e rfl).elim
    exact (h ⟨_,a⟩).elim
  · cases b
    · simp [Kind] at kl
      exact (kl x l).elim
    exact (e rfl).elim
  · cases b
    · exact (h ⟨_,a⟩).elim
    exact (e rfl).elim
  cases b
  · exact (e rfl).elim
  have hh : ∀ x y, Link rows i u x true → Start rows i u y false →
      block src W i y ≤ block src W i x := by
    rcases kl with ⟨e',_⟩|⟨e',_⟩|⟨e',_⟩|⟨_,_,good⟩ <;> first | exact good | contradiction
  exact ⟨(cmp a (early_out d)).trans (hit d),Finset.sup_le fun t h => hh x t l (mem_filter.mp h).2⟩

end OnlineReachabilityPreservers.Willow
