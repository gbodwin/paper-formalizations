import RestorableShortestPaths.CoreWindowReport

/-!
# Gathering suffix records with one arc per key per phase

The i-th ancestor edge at a vertex is the preceding ancestor message of
its parent. If a query leaves the active region, its known base suffix
supplies every remaining ancestor. Inactive vertices need not send this
fallback again because their base records were exchanged in advance.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H d f bits j : Nat} {s t x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {π : Scheme (Fin n)} {ρ : Family (Fin n)}
  {p : Route (Fin n)} {base : Cell n}

structure Plan (n : Nat) where
  parent : Fin n → Option (Fin n)
  fallback : Fin n → Route (Fin n)

namespace Plan

variable (A : Plan n)

def send : Nat → Fin n → Option (Arc (Fin n))
  | 0,x => match A.parent x with
    | none => (A.fallback x).reverse[0]?
    | some y => some (y,x)
  | j+1,x => match A.parent x with
    | none => (A.fallback x).reverse[j+1]?
    | some y => send j y

def collect (H : Nat) (x : Fin n) : Route (Fin n) :=
  ((List.range H).filterMap (fun j => A.send j x)).reverse

def Agrees (G : Graph (Fin n)) (π : Scheme (Fin n)) (s : Fin n)
    (good : Fin n → Prop) (H : Nat) : Prop :=
  ∀ x, good x →
    (A.parent x = none ∧ A.fallback x = tail H (π s x)) ∨
    ∃ y, A.parent x = some y ∧ good y ∧ Link G π s y x

variable {A : Plan n} {good : Fin n → Prop}

theorem Agrees.port (h : A.Agrees G π s good H)
    (hx : good x) (hy : A.parent x = some y) : G.adj y x := by
  rcases h x hx with ⟨h₁,_⟩ | ⟨z,hz,_,hl⟩
  · rw [h₁] at hy;contradiction
  obtain rfl := Option.some.inj (hy.symm.trans hz)
  exact hl.edge

theorem Agrees.send (h : A.Agrees G π s good H) (hx : good x) (hj : j < H) :
    A.send j x = (π s x).reverse[j]? := by
  induction j generalizing x with
  | zero =>
    rw [Plan.send]
    rcases h x hx with ⟨h₁,h₂⟩ | ⟨y,hy,_,hl⟩
    · rw [h₁,h₂,tail,← List.take_reverse]
      exact List.getElem?_take_of_lt hj
    · simp [hy,hl.path]
  | succ j ih =>
    rw [Plan.send]
    rcases h x hx with ⟨h₁,h₂⟩ | ⟨y,hy,hy',hl⟩
    · rw [h₁,h₂,tail,← List.take_reverse]
      exact List.getElem?_take_of_lt hj
    · simp [hy,hl.path,ih hy' (by omega)]

theorem Agrees.collect (h : A.Agrees G π s good H) (hx : good x) :
    A.collect H x = tail H (π s x) := by
  have hp (i : Nat) (hi : i ≤ H) :
      (List.range i).filterMap (fun j => A.send j x) = (π s x).reverse.take i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ,List.filterMap_append,ih (by omega),List.take_add_one]
      cases he : (π s x).reverse[i]? <;> simp [List.filterMap,h.send hx hi,he]
  rw [Plan.collect,hp H (Nat.le_refl _),List.take_reverse,List.reverse_reverse,tail]

end Plan

def basePlan (base : Cell n) : Plan n :=
  ⟨fun x => (base x).bind Label.parent,fun _ => []⟩

theorem BaseOK.agrees (h : BaseOK G ρ w s base) (hg : Generated G w (ρ [])) (H : Nat) :
    (basePlan base).Agrees G (ρ []) s (Reach G s) H := by
  intro x hx
  rcases link_or_root hg hx with rfl | ⟨y,hy⟩
  · left
    simp [basePlan,h _ hx,hg.scheme.self,label,tail]
  · exact .inr ⟨y,by simp [basePlan,h x hx,label,hy.path],hy.reach,hy⟩

def gather (base : Cell n) (H : Nat) (x : Fin n) : Option (Record n) :=
  (base x).map fun a => ⟨a,(basePlan base).collect H x⟩

theorem BaseOK.gather (h : BaseOK G ρ w s base) (hg : Generated G w (ρ [])) (H : Nat)
    (hx : Reach G s x) :
    Truncated.gather base H x = some (record w H (ρ [] s x)) := by
  rw [Truncated.gather,h x hx,(h.agrees hg H).collect hx]
  rfl

end RestorableShortestPaths.Distributed.Truncated
