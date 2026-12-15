import OnlineReachabilityPreservers.LarchRate
import OnlineReachabilityPreservers.GladeFrozen

/-! Record both endpoints of each comparison with its row label, even at repeated vertices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
variable {x y : V} {a : List I} {s : Finset (I × V)}

inductive Trace (rows : I → List V) : V → V → List I → Finset (I × V) → Prop
  | nil (x : V) : Trace rows x x [] ∅
  | cons {i x y z a s} : Before rows i x y → Trace rows y z a s →
      Trace rows x z (i::a) (insert (i,x) (insert (i,y) s))

theorem Trace.route (t : Trace rows x y a s) : Route rows x y a := by
  induction t with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

theorem Trace.label (t : Trace rows x y a s) {r : I × V} (m : r ∈ s) :
    r.1 ∈ a ∧ r.2 ∈ rows r.1 := by
  induction t with
  | nil => simp at m
  | cons f _ ih =>
    simp only [mem_insert] at m
    rcases m with rfl|rfl|m
    · exact ⟨List.mem_cons_self, f.1⟩
    · exact ⟨List.mem_cons_self, f.2.1⟩
    exact ⟨List.mem_cons_of_mem _ (ih m).1,(ih m).2⟩

theorem Trace.size (t : Trace rows x y a s) (nd : a.Nodup) : s.card = 2*a.length := by
  induction t with
  | nil => simp
  | @cons i x y z a s f rest ih =>
    obtain ⟨miss,simple⟩ := List.nodup_cons.mp nd
    have off (v : V) : (i,v) ∉ s := fun m => miss (rest.label m).1
    have first : (i,x) ∉ insert (i,y) s := by simp [off,listBefore_ne f]
    rw [card_insert_of_notMem first,card_insert_of_notMem (off y),ih simple,List.length_cons]
    omega

theorem record (t : Route rows x y a) : ∃ s, Trace rows x y a s := by
  induction t with
  | nil => exact ⟨_,.nil _⟩
  | cons f _ ih =>
    obtain ⟨s,ok⟩ := ih
    exact ⟨_,.cons f ok⟩

theorem Trace.lift {kept : I → List V} (t : Trace kept x y a s)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    Trace rows x y a s := by
  induction t with
  | nil => exact .nil _
  | @cons i _ _ _ _ _ step _ ih =>
    exact .cons (listBefore_of_sublist (ss i) (sub i) step) ih

end OnlineReachabilityPreservers.Larch
