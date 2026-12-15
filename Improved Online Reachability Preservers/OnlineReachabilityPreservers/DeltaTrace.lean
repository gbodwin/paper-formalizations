import OnlineReachabilityPreservers.DeltaSplit

/-! The short paths may meet repeatedly or form triangles. Use any of
the prescribed external paths to protect a turn, leaving their steps intact. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Delta
open Finset River MixedBlock Bay
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {S : Finset (Fin p)} {P : Fin p} {u x y v : Fin n}

def Via (rows : Fin p → List (Fin n)) (S : Finset (Fin p)) (P : Fin p) (x y : Fin n) : Prop :=
  ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, EightReturn rows P x y B C D

def Shield (rows : Fin p → List (Fin n)) (S : Finset (Fin p)) (P : Fin p) (u v : Fin n) : Prop :=
  (∃ z, Via rows S P u z ∧ Before rows P z v) ∧
  (∃ z, Before rows P u z ∧ Via rows S P z v)

def Ready (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p))
    (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ ⦃P u x y v⦄, Turn rows W T P u x y v → Shield rows S P u v

def longRows (rows : Fin p → List (Fin n)) (W : ℕ) :=
  univ.filter fun i => W < (rows i).length

theorem Turn.long (t : Turn rows W T P u x y v) : W < (rows P).length := by
  by_contra! small
  have short := (List.idxOf_lt_length_iff.mpr t.high.2.1).trans_le small
  have h := t.gap
  rw [Nat.div_eq_of_lt short] at h
  exact Nat.not_lt_zero _ h

theorem Turn.lift (t : Turn cut W T P u x y v) (h : Trace rows cut W)
    (ss : ∀ i, (rows i).Nodup) : Turn rows W T P u x y v := by
  have keep := h.keep P (t.long.trans_le (h.sub P).length_le)
  obtain ⟨B,C,D,on,b,c,d,q,r,one,two,three⟩ := t.returnPath
  refine ⟨t.marked,h.up ss t.high,h.up ss t.low,?_,?_,?_,B,C,D,(h.sub P).subset on,b,c,d,q,r,
    h.up ss one,h.up ss two,h.up ss three⟩
  · rw [← keep]; exact t.highEq
  · rw [← keep]; exact t.lowEq
  rw [← keep]; exact t.gap

theorem Via.down (route : Via rows S P x y) (keep : cut P = rows P)
    (all : ∀ i ∈ S, cut i = rows i) : ∃ B C D, EightReturn cut P x y B C D := by
  obtain ⟨B,b,C,c,D,d,on,pb,pc,pd,r,s,one,two,three⟩ := route
  refine ⟨B,C,D,by rwa [keep],pb,pc,pd,r,s,?_,?_,?_⟩ <;> unfold SourceAudit.BeforeIn
  · rw [all B b]; exact one
  · rw [all C c]; exact two
  rw [all D d]; exact three

theorem Shield.down (yes : Shield rows S P u v) (keep : cut P = rows P)
    (all : ∀ i ∈ S, cut i = rows i) : Left cut P u v ∧ Right cut P u v := by
  obtain ⟨⟨a,one,lt⟩,⟨b,gt,two⟩⟩ := yes
  obtain ⟨B,C,D,path⟩ := one.down keep all
  obtain ⟨E,F,G,rev⟩ := two.down keep all
  refine ⟨⟨a,B,C,D,path,?_⟩,⟨b,E,F,G,?_,rev⟩⟩ <;> unfold SourceAudit.BeforeIn
  · rw [keep]; exact lt
  rw [keep]; exact gt

/-- Either all rows satisfy the intersection and triangle conditions, or
only rows too long for one slot do and only those rows supply the bypasses. -/
def Frame (rows : Fin p → List (Fin n)) (W : ℕ) (S : Finset (Fin p)) : Prop :=
  (LinearMeet rows ∧ NoDirectedComparisonTriangle rows) ∨
  (WideMeet rows W ∧ WideSafe rows W ∧ S ⊆ longRows rows W)

theorem legal (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (frame : Frame rows W S) (ready : Ready rows W S T) :
    BridgeFree (Before (marked rows W T)) 8 := by
  rcases frame with ⟨meet,safe⟩|⟨meet,safe,sub⟩
  · exact Delta.split ss meet safe free (fun {_ _ _ _ _} t =>
      (ready t).down rfl (fun _ _ => rfl))
  intro d small
  refine ⟨fun b => ?_⟩
  obtain ⟨cut,h,⟨lift⟩⟩ := trace_bridge ss meet safe free b
  have guard : Guard cut W T := by
    intro i u x y v t
    have old := t.lift h ss
    exact (ready old).down (h.keep i old.long) (fun j hj => h.keep j (mem_filter.mp (sub hj)).2)
  exact (Delta.split (fun i => (h.sub i).nodup (ss i)) h.meet h.safe (h.free ss free)
    guard small).false lift

end OnlineReachabilityPreservers.Delta
