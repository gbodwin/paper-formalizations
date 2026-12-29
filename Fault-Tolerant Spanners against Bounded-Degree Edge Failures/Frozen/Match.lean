prelude
import Ports
namespace Ports
instance nodeEq {E : Type} [DecidableEq E] : DecidableEq (Node E) := by
  intro v w
  cases v <;> cases w <;> simp <;> infer_instance
open JointCover Fabric Host Transfer Traces
variable {E : Type} [DecidableEq E] {F : List E} {gs : List (Gap E)}
    {p : Code E} {d C L k : Nat} {a b : Pin E} {xs : List (Pin E)}

abbrev Arc (E : Type) := Node E × Node E
def Allowed (gs : List (Gap E)) (F : List E) (u : Arc E) :=
  u.1 = u.2 ∨ Adj gs F u.1 u.2

def Good (gs : List (Gap E)) (F : List E) (v w : Node E) (l : List (Arc E)) :=
  Trail id v w l ∧ ∀ a ∈ l, Allowed gs F a

theorem step {v w : Node E} (h : Allowed gs F (v,w)) :
    Good gs F v w [(v,w)] :=
  ⟨.step (v,w),by simpa⟩

theorem within {v w : Node E} (ht : a.1 ∈ F) (hv : v ∈ bag gs a) (hw : w ∈ bag gs a) :
    Good gs F v w [(v,w)] := by
  apply step
  by_cases he : v = w
  · exact .inl he
  · exact .inr ⟨he,.inl ⟨a,ht,hv,hw⟩⟩

theorem glue {v w z : Node E} {l r : List (Arc E)}
    (h : Good gs F v w l) (h' : Good gs F w z r) :
    Good gs F v z (l++r) :=
  ⟨.join h.1 h'.1,fun a ha => (List.mem_append.mp ha).elim (h.2 a) (h'.2 a)⟩

def bridge (z : Gap E × Nat) : List (Arc E) :=
  [(.inl z.1.1,.inr z),(.inr z,.inl z.1.2)]
def cross (a : Pin E) : Arc E := (.inl a,.inl (opp a))

def detour (a b : Pin E) : List (Pin E) → Nat → List (Arc E)
  | [], k => bridge ((a,b),k)
  | t::ts,k => bridge ((a,t),k) ++ [cross t] ++ detour (opp t) b ts (k+1)

theorem walk (ha : a.1 ∈ F) (hb : b.1 ∈ F) (hs : ∀ t ∈ xs, t.1 ∈ F)
    (hz : (gaps a b xs).zipIdx k ⊆ gs.zipIdx) :
    Good gs F (.inl a) (.inl b) (detour a b xs k) := by
  have aux (a b : Pin E) (k) (ha : a.1 ∈ F) (hb : b.1 ∈ F) (hz : ((a,b),k) ∈ gs.zipIdx) :
      Good gs F (.inl a) (.inl b) (bridge ((a,b),k)) :=
    glue (within ha (mem_center.mpr rfl) (mem_port.mpr ⟨hz,.inl rfl⟩))
      (within hb (mem_port.mpr ⟨hz,.inr rfl⟩) (mem_center.mpr rfl))
  induction xs generalizing a k with
  | nil => exact aux a b k ha hb (hz (by simp [gaps,List.zipIdx_cons]))
  | cons t ts ih =>
    have ht := hs t (by simp)
    rw [gaps,List.zipIdx_cons] at hz
    have hc : Good gs F (.inl t) (.inl (opp t)) [cross t] := by
      apply step
      refine .inr ⟨?_,.inr ⟨t,ht,rfl,rfl⟩⟩
      obtain ⟨e,i⟩ := t
      cases i <;> simp [opp]
    exact glue (glue (aux a t k ha ht (hz (by simp))) hc)
      (ih (a := opp t) (k := k+1) ht (fun z h => hs z (by simp [h]))
        (fun _ h => hz (List.mem_cons_of_mem _ h)))

omit [DecidableEq E] in
theorem detour_length (a b : Pin E) (xs : List (Pin E)) (k : Nat) :
    (detour a b xs k).length = 3*xs.length+2 := by
  induction xs generalizing a k with
  | nil => rfl
  | cons t ts ih =>
    simp only [detour,List.length_append,bridge,List.length_cons,List.length_nil,ih]
    omega

def portCost (e : Arc E) (z : Gap E × Nat) := mass (bridge z) (hit e)
def matchCost (e : Arc E) (a : Pin E) := hit e (cross a)

theorem detour_cost (e : Arc E) (a b : Pin E) (xs : List (Pin E)) (k : Nat) :
    mass (detour a b xs k) (hit e) =
    mass ((gaps a b xs).zipIdx k) (portCost e) + mass xs (matchCost e) := by
  induction xs generalizing a k with
  | nil => simp [gaps,detour,List.zipIdx_cons,portCost]
  | cons t ts ih =>
    rw [detour,appMass,appMass,ih,gaps,List.zipIdx_cons,mcons,mcons,mcons,mnil]
    unfold portCost matchCost
    omega

theorem numbered {J A : Type} (l : List J) (hn : l.Nodup) (r : J → List A) (k : Nat) :
    ∃ start : J → Nat, (l.flatMap r).zipIdx k = l.flatMap (fun j => (r j).zipIdx (start j)) := by
  classical
  induction l generalizing k with
  | nil => exact ⟨fun _ => 0,rfl⟩
  | cons j l ih =>
    obtain ⟨h,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨s,hs⟩ := ih ht (k+(r j).length)
    refine ⟨fun x => if x = j then k else s x,?_⟩
    rw [List.flatMap_cons,List.zipIdx_append,hs,List.flatMap_cons]
    simp only [ite_true,eq_self]
    apply congrArg
    clear hs ht hn ih
    induction l with
    | nil => rfl
    | cons x xs hx =>
      simp only [List.mem_cons,not_or] at h
      rw [List.flatMap_cons,List.flatMap_cons,hx h.2]
      simp [Ne.symm h.1]

theorem port_budget (gs : List (Gap E)) (e : Arc E) :
    mass gs.zipIdx (portCost e) ≤ 2 := by
  have hi : (gs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  have hz : gs.zipIdx.Nodup := List.Pairwise.imp
    (fun _eq h => _eq (congrArg Prod.snd h)) (List.pairwise_map.mp hi)
  obtain ⟨v,w⟩ := e
  cases v <;> cases w
  · unfold portCost; simp [bridge,hit,mconst]
  · rename_i x z
    apply one_owner hz (j := z)
    · intro y _
      simp [portCost,bridge,hit]
      split <;> decide
    · intro y _ h
      simp [portCost,bridge,hit,Ne.symm h]
  · rename_i z x
    apply one_owner hz (j := z)
    · intro y _
      simp [portCost,bridge,hit]
      split <;> decide
    · intro y _ h
      simp [portCost,bridge,hit,Ne.symm h]
  · unfold portCost; simp [bridge,hit,mconst]

theorem match_budget (h : Valid F d L C p) (e : Arc E) :
    mass (names F d) (fun j => mass (p j) (matchCost e)) ≤ C := by
  obtain ⟨v,w⟩ := e
  cases v with
  | inr z => unfold matchCost; simp [hit,cross,mconst]
  | inl t =>
    apply Nat.le_trans _ (h.cap t.1)
    apply mono
    intro j _
    apply mono
    intro a _
    by_cases ha : a = t
    · subst a
      simp [matchCost,hit,cross]
      split <;> decide
    · simp [matchCost,hit,cross,ha]

theorem paths (hn : F.Nodup) (h : Valid F d L C p) :
    ∃ r : Job E → List (Arc E),
      (∀ j ∈ names F d, Good (graph F d p) F (.inl (j.1,false)) (.inl (j.1,true)) (r j) ∧
        (r j).length ≤ 3*L+2) ∧
      ∀ e, mass (names F d) (fun j => mass (r j) (hit e)) ≤ 2+C := by
  have uniq : (names F d).Nodup := by
    apply Grid.uniqJoin hn Prod.fst
    · intro x
      exact Grid.uniqMap List.nodup_range (by intro i j h; simpa using h)
    · intro x a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
  obtain ⟨s,hs⟩ := numbered _ uniq (row p) 0
  refine ⟨fun j => detour (j.1,false) (j.1,true) (p j) (s j),?_,?_⟩
  · intro j hj
    have ht : j.1 ∈ F := by
      obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp hj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      exact he
    refine ⟨walk ht ht (h.support j hj) ?_,by rw [detour_length]; have := h.bound j hj; omega⟩
    unfold graph
    rw [hs]
    exact fun _ ha => List.mem_flatMap.mpr ⟨j,hj,ha⟩
  · intro e
    simp only [detour_cost]
    rw [mplus]
    apply Nat.add_le_add _ (match_budget h e)
    have hb := port_budget (graph F d p) e
    unfold graph at hb
    rw [hs,mjoin] at hb
    exact hb
end Ports
