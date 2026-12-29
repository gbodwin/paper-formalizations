import Amplification.Detour
open SimpleGraph Finset
namespace Amplification.Product
open scoped Classical
noncomputable section
variable {V : Type*} {k : ℕ} {T : Finset V}

abbrev Context (T : Finset V) (i : Fin k) := {j : Fin k // j ≠ i} → T

def fill (i : Fin k) (c : Context T i) (v : V) (j : Fin k) :=
  if h : j = i then v else (c ⟨j,h⟩).val

def vec (z : Fin k → T) (i : Fin k) := (z i).val

def active (T : Finset V) (k : ℕ) (w : ℕ × (Fin k → V)) : Prop :=
  (∃ i : Fin k, ∃ c : Context T i, ∃ v : V, w = (i.val*k, fill i c v)) ∨
  (∃ d : Fin (k*k), ∃ z : Fin k → T, w = (d.val, vec z))

abbrev Node (T : Finset V) (k : ℕ) := {w // active T k w}

def lay (T : Finset V) (k : ℕ) : Layout (Node T k) V k :=
  ⟨fun a => a.val.1, fun a => a.val.2⟩

def copy (i : Fin k) (c : Context T i) (v : V) : Node T k :=
  ⟨(i.val*k,fill i c v), Or.inl ⟨i,c,v,rfl⟩⟩

def port (d : Fin (k*k)) (z : Fin k → T) : Node T k :=
  ⟨(d.val,vec z),Or.inr ⟨d,z,rfl⟩⟩

@[simp] lemma copy_x (i : Fin k) (c : Context T i) (v : V) :
    (lay T k).x (copy i c v) i = v := by simp [lay,copy,fill]

lemma copy_off (i : Fin k) (c : Context T i) (v : V) (j : Fin k) (hj : j ≠ i) :
    (lay T k).x (copy i c v) j = (c ⟨j,hj⟩).val := by simp [lay,copy,fill,hj]

lemma node_ext {a b : Node T k} (hl : (lay T k).level a = (lay T k).level b)
    (hx : ∀ i, (lay T k).x a i = (lay T k).x b i) : a = b :=
  Subtype.ext (Prod.ext hl (funext hx))

def Link (G : SimpleGraph V) (T : Finset V) (k : ℕ) (a b : Node T k) : Prop :=
  (∃ z : Fin k → T, ∃ d d' : Fin (k*k), d.val + 1 = d'.val ∧ a = port d z ∧ b = port d' z) ∨
  ∃ i : Fin k, ∃ c : Context T i, ∃ u v, G.Adj u v ∧ a = copy i c u ∧ b = copy i c v

def graph (G : SimpleGraph V) (T : Finset V) (k : ℕ) : SimpleGraph (Node T k) :=
  fromRel (Link G T k)

variable {G : SimpleGraph V} {a b : Node T k}

lemma link_step (h : Link G T k a b) : (lay T k).Step (fun _ => G) a b := by
  rcases h with ⟨z,d,d',hd,rfl,rfl⟩|⟨i,c,u,v,e,rfl,rfl⟩
  · exact .inl ⟨rfl,hd.ge,show d.val ≤ d'.val + 1 by omega⟩
  · exact .inr ⟨i,rfl,rfl,fun j hj => by rw [copy_off _ _ _ _ hj,copy_off _ _ _ _ hj],
      by simpa only [copy_x]⟩

lemma step (h : (graph G T k).Adj a b) : (lay T k).Step (fun _ => G) a b := by
  rcases ((fromRel_adj ..).mp h).2 with h|h
  · exact link_step h
  rcases link_step h with ⟨he,h₁,h₂⟩|⟨i,h₁,h₂,h₃,e⟩
  · exact .inl ⟨he.symm,h₂,h₁⟩
  · exact .inr ⟨i,h₂,h₁,fun j hj => (h₃ j hj).symm,e.symm⟩

def context (u v : Fin k → T) (i : Fin k) : Context T i :=
  fun j => if j.val < i then v j.val else u j.val

def lift (u v : Fin k → T) (i : Fin k) := copy i (context u v i)

def first (hk : 0 < k) (u : Fin k → T) := port ⟨0,Nat.mul_pos hk hk⟩ u
def last (hk : 0 < k) (v : Fin k → T) :=
  port ⟨(k-1)*k,Nat.mul_lt_mul_of_pos_right (by omega) hk⟩ v

lemma copies (hk : 0 < k) (u v : Fin k → T) :
    (lay T k).CopyAt (first hk u) (last hk v) (lift u v) := by
  intro i a ha
  refine node_ext ha.1.symm ?_
  intro j
  unfold lift
  by_cases hj : j = i
  · subst j; rw [copy_x]
  rw [copy_off _ _ _ _ hj]
  by_cases ht : j < i
  · simp only [context,ht,ite_true]
    exact (ha.2.1 j ht).symm
  · simp only [context,ht,ite_false]
    exact (ha.2.2 j (lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hj))).symm

lemma copy_adj (i : Fin k) (c : Context T i) {u v : V} (h : G.Adj u v) :
    (graph G T k).Adj (copy i c u) (copy i c v) := by
  refine (fromRel_adj ..).mpr ⟨?_,Or.inl (Or.inr ⟨i,c,u,v,h,rfl,rfl⟩)⟩
  intro e
  exact h.ne (by simpa only [copy_x] using congrArg (fun a => (lay T k).x a i) e)

lemma walk_port (G : SimpleGraph V) (z : Fin k → T) (d n : ℕ)
    (hd : d < k*k) (hn : d+n < k*k) :
    ∃ w : (graph G T k).Walk (port ⟨d,hd⟩ z) (port ⟨d+n,hn⟩ z), w.length = n := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    have e : (graph G T k).Adj (port ⟨d+n,by omega⟩ z) (port ⟨d+(n+1),hn⟩ z) := by
      refine (fromRel_adj ..).mpr ⟨?_,Or.inl (.inl ⟨z,⟨d+n,by omega⟩,_,rfl,rfl,rfl⟩)⟩
      intro eq
      have f : d+n = d+(n+1) := congrArg (lay T k).level eq
      omega
    exact ⟨w.append e.toWalk,by simp [hw]⟩
end
end Amplification.Product
