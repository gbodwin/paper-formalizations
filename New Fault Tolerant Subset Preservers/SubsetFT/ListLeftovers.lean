import SubsetFT.CentralCount
namespace SubsetFT.Central
open Scale Review Select
variable {n L : Nat} {s t x y v : Fin n} {G : Rel n} {l k m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

variable {p lastQ : Fin n → Fin n} {S : Hit.V n}

def Gives (G : Rel n) (w : Cost n A) (s t x : Fin n) (l : Hit.V n) :=
  ∃ k, Pick G w s t k ∧ Pick (cut G (.vertex x)) w s t l ∧ k ≠ l

/-- Lines 420–432 with paths identified by vertex lists. The ambient domain
is a short changed replacement with fixed target in S. -/
def Unassigned (G : Rel n) (w : Cost n A) (s : Fin n) (p lastQ : Fin n → Fin n)
    (S : Hit.V n) (t : Fin n) (l : Hit.V n) :=
  ∀ z, ¬Record G w s p S (fun x j => lastQ x = j) t z l

/-- The correct iff for lists quantifies over ALL generating faults.
In particular, the forward implication used in counting still holds. -/
theorem unassignedIff (pos : Positive G w) (un : Unique G w)
    (out : Out G (tree G p) w s)
    (labels : ∀ x, Below G w s p x x → Below G w s p x (lastQ x)) (ht : t ∈ S) :
    Unassigned G w s p lastQ S t l ↔
    ∀ x, Gives G w s t x l → LCA (Below G w s p) x t (lastQ x) := by
  constructor
  · rintro free x ⟨k,a,b,ne⟩
    have xt := Directed.belongs (dV:=true) pos out (changed un out a b ne)
    exact Classical.byContradiction fun bad =>
      free _ ⟨ht,x,k,rfl,labels x xt.self,bad,a,b,ne⟩
  rintro all z ⟨_,x,k,rfl,_,bad,a,b,ne⟩
  exact bad (all x ⟨k,a,b,ne⟩)

/-- Each remaining route can be charged to a counted (target,fault)
pair, even when several faults give one list. -/
theorem charge (pos : Positive G w) (un : Unique G w)
    (out : Out G (tree G p) w s)
    (labels : ∀ x, Below G w s p x x → Below G w s p x (lastQ x))
    (hp : Intersections (Below G w s p) lastQ) (S : Hit.V n) :
    ∃ D : Hit.Family n, D.length ≤ S.length * height n ∧
      ∀ t ∈ S, ∀ l, (∃ x, Gives G w s t x l) → Unassigned G w s p lastQ S t l → l ∈ D := by
  classical
  obtain ⟨C,hc,inc⟩ := claim22 pos hp S
  have one : ∀ y : Fin n × Fin n, ∃ l, ∀ m, Gives G w s y.1 y.2 m → l = m := by
    intro y
    by_cases ex : ∃ m, Gives G w s y.1 y.2 m
    · obtain ⟨m,_,_,q,_⟩ := ex
      exact ⟨m,fun _ g => only un (cutSub _ _) q g.choose_spec.2.1⟩
    exact ⟨[],fun m g => False.elim (ex ⟨m,g⟩)⟩
  refine ⟨C.map (fun i => Classical.choose (one i)),by simpa,?_⟩
  rintro t ht l ⟨x,g⟩ free
  have eq := (unassignedIff pos un out labels ht).mp free x g
  exact List.mem_map.mpr ⟨(t,x),inc t ht x eq,Classical.choose_spec (one (t,x)) l g⟩

end SubsetFT.Central
