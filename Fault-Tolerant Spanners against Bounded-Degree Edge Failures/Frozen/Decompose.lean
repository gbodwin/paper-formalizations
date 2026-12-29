prelude
import Potential
namespace Host
open JointCover Fabric
variable {V E A : Type} {phys : E → V × V} {g : A → V × V} {G H : List E}
    {vs : List V} {D : List A} {h k m W : Nat}

def rate (m W : Nat) := W * (2*m*m)
def tax (h k m W : Nat) := rate m W * span h k
def allowance (n h k m W : Nat) := n*((k+1)*(k+1))*tax h k m W

theorem endpoint_charge [DecidableEq V] (hv : ∀ v, v ∈ vs)
    (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2)
    (load_ok : ∀ v, load g D v ≤ W) (w : V → Nat) :
    mass D (fun a => w (g a).1 + w (g a).2) ≤ mass vs w * W := by
  let cost := fun (a : A) (v : V) => incident g v a * w v
  calc
    _ ≤ mass D (fun a => mass vs (cost a)) := by
      apply mono
      intro a ha
      let atX := fun v => hit (g a).1 v * w v
      let atY := fun v => hit (g a).2 v * w v
      have hx : w (g a).1 ≤ mass vs atX := by
        simpa [atX,hit] using summand (hv (g a).1) atX
      have hy : w (g a).2 ≤ mass vs atY := by
        simpa [atY,hit] using summand (hv (g a).2) atY
      apply Nat.le_trans (Nat.add_le_add hx hy)
      rw [← mplus]
      apply mono
      intro v _
      have hne := hd a ha
      by_cases hx' : v = (g a).1
      · subst v
        simp [cost,atX,atY,incident,hit,hne]
      by_cases hy' : v = (g a).2
      · subst v
        simp [cost,atX,atY,incident,hit,hx']
      simp [atX,atY,hit,hx',hy']
    _ = mass vs (fun v => mass D (fun a => cost a v)) := swapMass D vs cost
    _ ≤ mass vs (fun v => w v * W) := by
      apply mono
      intro v _
      unfold cost
      rw [mscale,Nat.mul_comm (w v)]
      exact Nat.mul_le_mul_right _ (load_ok v)
    _ = _ := mscale _ _ _

theorem separated_charge [DecidableEq V]
    (hv : ∀ v, v ∈ vs) (hm : 0 < m) (hk : 0 < k) (hs : vs.length ≤ m^k)
    (sub : H ⊆ G)
    (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (load_ok : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a))
    (far : ∀ a ∈ D, ¬AtMost phys H (span h k) (g a)) :
    D.length*m^k ≤ (potential phys G vs h m k - potential phys H vs h m k)*rate m W := by
  let w := fun v => value phys G vs h m k v - value phys H vs h m k v
  calc
    _ = mass D (fun _ => m^k) := (mconst _ _).symm
    _ ≤ mass D (fun a => (w (g a).1 + w (g a).2)*(2*m*m)) :=
      mono (fun a ha => separation sub hv hm hk hs (near a ha) (far a ha))
    _ = mass D (fun a => w (g a).1 + w (g a).2)*(2*m*m) := mscale _ _ _
    _ ≤ mass vs w * W * (2*m*m) := Nat.mul_le_mul_right _ (endpoint_charge hv hd load_ok w)
    _ = _ := by
      unfold w potential rate
      rw [delta (value_le sub),Nat.mul_assoc]

variable [DecidableEq E]

def Stable (phys : E → V × V) (G : List E) (vs : List V) (h k m W : Nat) : Prop :=
  ∀ S : List E, S ⊆ G →
    (potential phys G vs h m k - potential phys (avoid G S) vs h m k)*tax h k m W ≤
      S.length*m^k

def Split (G K H : List E) : Prop := ∀ e, e ∈ G ↔ e ∈ K ++ H

theorem split_more {K S : List E} (hs : Split G K H) (sub : S ⊆ H) :
    Split G (K++S) (avoid H S) := by
  intro e
  rw [hs e,List.append_assoc,List.mem_append,List.mem_append,List.mem_append,avoid_iff]
  constructor
  · rintro (h|h)
    · exact .inl h
    by_cases h' : e ∈ S
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨h,h'⟩)
  · rintro (h|h|h)
    · exact .inl h
    · exact .inr (sub h)
    · exact .inr h.1

/-- Minimize retained-edge cost plus remaining neighbourhood potential.
This counts occurrences, so duplicate edges in a cut also incur a charge. -/
theorem minimize (phys : E → V × V) (G : List E) (vs : List V) (h k m W : Nat) :
    ∃ K H, Split G K H ∧ Stable phys H vs h k m W ∧
      K.length*m^k ≤ potential phys G vs h m k * tax h k m W := by
  let p := fun H => potential phys H vs h m k * tax h k m W
  suffices aux : ∀ n, ∀ K H, Split G K H → K.length*m^k + p H = n →
      ∃ K' H', Split G K' H' ∧ Stable phys H' vs h k m W ∧ K'.length*m^k ≤ n by
    exact aux (p G) [] G (fun _ => Iff.rfl) (by simp)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K H hsplit hprice
    by_cases good : Stable phys H vs h k m W
    · exact ⟨K,H,hsplit,good,by omega⟩
    have bad : ∃ S : List E, S ⊆ H ∧ S.length*m^k < p H - p (avoid H S) := by
      apply Classical.byContradiction
      intro no'
      apply good
      intro S sub
      rw [Nat.sub_mul]
      exact Nat.le_of_not_gt fun hl => no' ⟨S,sub,hl⟩
    obtain ⟨S,sub,loss⟩ := bad
    have cheaper : (K++S).length*m^k + p (avoid H S) < n := by
      rw [List.length_append,Nat.add_mul]
      omega
    obtain ⟨K',H',ss,st,hb⟩ := ih _ cheaper _ _ (split_more hsplit sub) rfl
    exact ⟨K',H',ss,st,by omega⟩

theorem decompose (phys : E → V × V) (G : List E) (vs : List V)
    (h k m W : Nat) (hm : 0 < m) :
    ∃ K H, Split G K H ∧ Stable phys H vs h k m W ∧
      K.length ≤ allowance vs.length h k m W := by
  obtain ⟨K,H,ss,st,hc⟩ := minimize phys G vs h k m W
  refine ⟨K,H,ss,st,Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hm : 0 < m^k)⟩
  apply Nat.le_trans hc
  apply Nat.le_trans (Nat.mul_le_mul_right _ bounded)
  unfold allowance
  exact Nat.le_of_eq (by ac_rfl)

theorem half [DecidableEq V]
    (hv : ∀ v, v ∈ vs) (hm : 0 < m) (hk : 0 < k) (hs : vs.length ≤ m^k)
    (hh : 0 < h) (st : Stable phys G vs h k m W)
    (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2) (load_ok : ∀ v, load g D v ≤ W)
    (near : ∀ a ∈ D, AtMost phys G h (g a))
    {S : List E} (sub : S ⊆ G)
    (far : ∀ a ∈ D, ¬AtMost phys (avoid G S) (span h k) (g a))
    {r : Nat} (small : S.length ≤ r * span h k) : D.length ≤ r := by
  have hsub : avoid G S ⊆ G := fun _ he => (avoid_iff.mp he).1
  have a := separated_charge hv hm hk hs hsub hd load_ok near far
  have cap := st S sub
  unfold tax at cap
  rw [← Nat.mul_assoc] at cap
  have h1 := Nat.le_trans (Nat.mul_le_mul_right (span h k) a)
    (Nat.le_trans cap (Nat.mul_le_mul_right _ small))
  rw [Nat.mul_right_comm r] at h1
  have hpos : 0 < span h k := by unfold span; exact Nat.add_pos_left (Nat.mul_pos hk hh) _
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h1 hpos) (Nat.pow_pos hm)

end Host

