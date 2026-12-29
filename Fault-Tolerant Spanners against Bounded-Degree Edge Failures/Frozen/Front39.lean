prelude
import Shift39

namespace Cheapest39
open JointCover Fabric
variable {U E : Type} [DecidableEq U] {x y z : U} {phys : E → U × U} {w : E → Nat}
  {G p q : List E} {L : Nat}

abbrev Row (U E : Type) := List (U × List E)
def best (w : E → Nat) (y : U) : Row U E → Option (List E)
  | [] => none
  | (x,p)::r =>
    let b := best w y r
    if x=y then
      match b with
      | none => some p
      | some q => if mass p w ≤ mass q w then some p else some q
    else b

theorem select {r : Row U E} (h : best w y r = some p) : (y,p) ∈ r := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    obtain ⟨x,u⟩ := a
    by_cases he : x=y
    · subst x
      cases hr : best w y r with
      | none => simp [best,hr] at h; simp [h]
      | some v =>
        by_cases hh : mass u w ≤ mass v w
        · simp [best,hr,hh] at h; simp [h]
        · simp [best,hr,hh] at h;exact List.mem_cons_of_mem _ (ih (hr.trans (congrArg some h)))
    · simp [best,he] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem cheapest {r : Row U E} (w : E → Nat) (h : (y,p) ∈ r) :
    ∃ q, best w y r = some q ∧ mass q w ≤ mass p w := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    obtain ⟨x,u⟩ := a
    rcases List.mem_cons.mp h with he|he
    · cases he
      cases hr : best w y r with
      | none => exact ⟨p,by simp [best,hr],Nat.le_refl _⟩
      | some v =>
        by_cases hh : mass p w ≤ mass v w
        · exact ⟨p,by simp [best,hr,hh],Nat.le_refl _⟩
        · exact ⟨v,by simp [best,hr,hh],Nat.le_of_not_ge hh⟩
    · obtain ⟨v,hv,hc⟩ := ih he
      by_cases hx : x=y
      · by_cases hh : mass u w ≤ mass v w
        · exact ⟨u,by simp [best,hx,hv,hh],Nat.le_trans hh hc⟩
        · exact ⟨v,by simp [best,hx,hv,hh],hc⟩
      · exact ⟨v,by simp [best,hx,hv],hc⟩

def proposal (r : Row U E) (w : E → Nat) (e : E) (x y : U) : Row U E :=
  match best w x r with
  | none => []
  | some p => [(y,p++[e])]

def step (phys : E → U × U) (G : List E) (w : E → Nat) (x : U) (r : Row U E) : Row U E :=
  (x,[]) :: G.flatMap fun e =>
    proposal r w e (phys e).1 (phys e).2 ++ proposal r w e (phys e).2 (phys e).1

def table (phys : E → U × U) (G : List E) (w : E → Nat) (x : U) : Nat → Row U E
  | 0 => [(x,[])]
  | i+1 => step phys G w x (table phys G w x i)

theorem width (phys : E → U × U) (G : List E) (w : E → Nat) (x : U) (i : Nat) :
    (table phys G w x i).length ≤ 1 + 2*G.length := by
  cases i with
  | zero => simp [table]
  | succ i =>
    rw [table,step,List.length_cons,List.length_flatMap,Nat.mul_comm 2,Nat.add_comm 1]
    apply Nat.succ_le_succ
    apply Nat.le_trans _ (Nat.le_of_eq (mconst G 2))
    apply mono
    intro e _
    rw [List.length_append]
    unfold proposal
    split <;> split <;> simp

def Adj (phys : E → U × U) (e : E) (x y : U) := phys e = (x,y) ∨ phys e = (y,x)

omit [DecidableEq U] in
theorem edge {e : E} (h : Adj phys e x y) : Trail phys x y [e] := by
  have ha := Trail.step (ends := phys) e
  rcases h with h|h <;> rw [h] at ha
  · exact ha
  · exact .flip ha

theorem step_ok {r : Row U E} {e : E} (he : e ∈ G)
    (h : ∀ a ∈ r, Connects phys G L (x,a.1) a.2) (ha : Adj phys e y z)
    {a : U × List E} (hh : a ∈ proposal r w e y z) :
    Connects phys G (L+1) (x,a.1) a.2 := by
  unfold proposal at hh
  split at hh
  · contradiction
  next p hp =>
    obtain rfl := List.mem_singleton.mp hh
    obtain ⟨ht,hl,hs⟩ := h _ (select hp)
    exact ⟨.join ht (edge ha),by simp_all only [List.length_append,List.length_cons,List.length_nil,
      Nat.add_le_add_iff_right],fun _ hm => (List.mem_append.mp hm).elim (hs _)
      fun he' => (List.mem_singleton.mp he').symm ▸ he⟩

theorem sound (phys : E → U × U) (G : List E) (w : E → Nat) (x : U) (L : Nat) :
    ∀ a ∈ table phys G w x L, Connects phys G L (x,a.1) a.2 := by
  induction L with
  | zero =>
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨.stay _,Nat.zero_le _,by simp⟩
  | succ l ih =>
    intro a h
    rw [table,step] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.stay _,Nat.zero_le _,by simp⟩
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hp with h|h
    · exact step_ok he ih (.inl rfl) h
    · exact step_ok he ih (.inr rfl) h
end Cheapest39
