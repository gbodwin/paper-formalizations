import SubsetFT.ForcedGrid
import SubsetFT.DistanceReview
namespace SubsetFT.Transfer.Hard
open Label Rect Review
variable {n k : Nat} {F : Hard n k} {i j : Fin k}
variable {H : Rel (codec n k).nodes.length}

def potential : Label n k → Nat
  | line a => a
  | right _ a => a
  | _ => 0

/-- L1068. The intact line itself realizes the distance. -/
theorem intactLine (F : Hard n k) :
    Best F.net (unit _) (source n k) (target n k) (last k) := by
  constructor
  · have path : Walk F.net (unit _) (source n k) (key (line (last k))) (0+(last k-0)) :=
      Code.chain (fun z => key (line z)) .nil (Nat.zero_le _)
        (fun a _ h => Code.edge (line_in (by omega)) (line_in h) (.lineStep a))
    simpa using path
  have step : ∀ u v, F.Arc u v → potential v ≤ potential u + 1 := by
    intro u v e
    cases e <;> simp only [potential,R] <;> omega
  have low : ∀ {v d}, Walk F.net (unit _) (source n k) v d →
      potential ((codec n k).read v) ≤ d := by
    intro v d p
    induction p with
    | nil =>
      unfold source key
      rw [Code.inverse (line_in (Nat.zero_le _))]
      exact Nat.zero_le _
    | step _ e ih => exact Nat.le_trans (step _ _ e.2.2) (Nat.succ_le_succ ih)
  intro d p
  have h := low p
  unfold target key at h
  rw [Code.inverse (line_in (Nat.le_refl _))] at h
  exact h

abbrev Visit (n k : Nat) := Fin (codec n k).nodes.length → Nat → Prop
def ordered (F : Hard n k) (seen : Visit n k) (i j : Fin k) :=
  ∃ a b, seen (key (base (F.s i))) a ∧ seen (key (base (F.t j))) b ∧ a ≤ b

def markedVia (F : Hard n k) (H : Rel (codec n k).nodes.length) (seen : Visit n k) (i j : Fin k) (v : Fin n) (m : Nat) :=
  F.limit i j < m ∨ ∃ r : Fin k, r.val ≤ i.val ∧ ∃ b,
    Walk (reduced n k H) (unit n) (F.s r) v b ∧ price r + 2 + b ≤ m ∧ ∃ z, z + b = m ∧ seen (key (base (F.s r))) z

def markedState (F : Hard n k) (H : Rel (codec n k).nodes.length) (seen : Visit n k) (i j : Fin k) :
    Label n k → Nat → Prop
  | .base v, m => F.markedVia H seen i j v m
  | .line a, m => F.safe i j a m
  | .left r a, m => ∃ d, F.safe i j (start r) d ∧ m = d+1+a
  | .right r a, m => ∃ d, F.markedVia H seen i j (F.t r) d ∧ seen (key (base (F.t r))) d ∧ m = d+1+a

variable {seen : Visit n k}

theorem markedStep {a b : Label n k} {m : Nat} (sub : Sub H F.net)
    (no : ¬ F.ordered seen i j) (now : seen (key a) m) (next : seen (key b) (m+1))
    (e : F.Arc a b) (edge : H (key a) (key b))
    (ne : a ≠ line (F.fail i j)) (_ : b ≠ line (F.fail i j))
    (hyp : F.markedState H seen i j a m) : F.markedState H seen i j b (m+1) := by
  cases e with
  | lineStep z =>
    have miss : z ≠ F.fail i j := fun eq => ne (by rw [eq])
    change F.safe i j z m at hyp
    change F.safe i j (z+1) (m+1)
    unfold safe at *
    omega
  | take r => exact ⟨m,hyp,rfl⟩
  | along r z =>
    obtain ⟨d,h,rfl⟩ := hyp
    exact ⟨d,h,rfl⟩
  | enter r =>
    obtain ⟨d,h,rfl⟩ := hyp
    have eq := addL r
    have le := h.1
    by_cases ri : r.val ≤ i.val
    · exact Or.inr ⟨r,ri,0,.nil,by omega,_,rfl,next⟩
    have later := F.order (Nat.lt_of_not_ge ri) j
    have high := h.2 (by unfold fail;unfold out at later;omega)
    have len : last k ≤ price r := Nat.le_add_right _ _
    exact Or.inl (by omega)
  | old h =>
    rcases hyp with high|⟨r,ri,d,q,le,z,h,visit⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨r,ri,_,.step q edge,by unfold unit;omega,z,by unfold unit;omega,visit⟩
  | leave r => exact ⟨m,hyp,now,rfl⟩
  | back r z =>
    obtain ⟨d,h,t,rfl⟩ := hyp
    exact ⟨d,h,t,rfl⟩
  | land h l =>
    obtain ⟨d,w,t,rfl⟩ := hyp
    have bound := F.last_le h l
    have len : F.out h l ≤ F.R h l := by unfold R;omega
    refine And.intro (by omega) ?_
    intro late
    apply Nat.lt_of_not_ge
    intro le
    rcases w with bad|⟨r,ri,z,q,lo,a,eq,visit⟩
    · omega
    have incl : Sub (reduced n k H) F.G := by
      intro a b e
      have e' := (sub e).2.2
      rw [Code.inverse (base_in _),Code.inverse (base_in _)] at e'
      cases e' with | old a => exact a
    obtain ⟨rfl,rfl,rfl,_⟩ := F.identify ri late ((F.opt r l).2 (q.mono incl)) (by omega)
    exact no ⟨a,d,visit,t,by omega⟩

theorem run {u : Fin (codec n k).nodes.length} {m d : Nat} {l}
    (no : ¬ F.ordered seen i j)
    (hyp : F.markedState F.net seen i j ((codec n k).read u) m)
    (r : route (F.damaged i j) (unit _) (target n k) u l d)
    (log : ∀ a v, (u::l)[a]? = some v → seen v (m+a)) :
    F.safe i j (last k) (m+d) := by
  induction l generalizing u m d with
  | nil =>
    obtain ⟨rfl,rfl⟩ := r
    unfold target key at hyp
    rw [Code.inverse (line_in (Nat.le_refl _))] at hyp
    exact hyp
  | cons y l ih =>
    obtain ⟨⟨⟨su,sy,e⟩,a,b⟩,d,q,rfl⟩ := r
    have st := markedStep (H := F.net) (fun _ _ z => z) no
      (by unfold key; rw [su];exact log 0 _ rfl)
      (by unfold key; rw [sy];exact log 1 _ rfl) e
      (by unfold key;rw [su,sy];exact ⟨su,sy,e⟩)
      (fun h => a (su.symm.trans (congrArg _ h)))
      (fun h => b (sy.symm.trans (congrArg _ h))) hyp
    rw [← Nat.add_assoc]
    apply ih st q
    intro c v mem
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact log (c+1) _ mem

/-- L1072–1076. Every optimal route after deleting the indicated line
vertex visits both indexed endpoints in order, allowing coincident ends. -/
theorem passes {l d} (r : route (F.damaged i j) (unit _) (target n k) (source n k) l d)
    (best : Best (F.damaged i j) (unit _) (source n k) (target n k) d) :
    ∃ a b : Nat, (source n k :: l)[a]? = some (key (base (F.s i))) ∧
      (source n k :: l)[b]? = some (key (base (F.t j))) ∧ a ≤ b := by
  apply Classical.byContradiction
  intro no
  let seen : Visit n k := fun v a => (source n k :: l)[a]? = some v
  have init : F.markedState F.net seen i j ((codec n k).read (source n k)) 0 := by
    unfold source key
    rw [Code.inverse (line_in (Nat.zero_le _))]
    exact And.intro (Nat.le_refl _) (fun h => False.elim (Nat.not_lt_zero _ h))
  have final := run (seen := seen) no init r (by intro a v h;rw [Nat.zero_add];exact h)
  have u := F.last_le i j
  unfold out at u
  have := final.2 (by unfold fail;omega)
  have := best.2 (F.path i j)
  omega
end SubsetFT.Transfer.Hard
