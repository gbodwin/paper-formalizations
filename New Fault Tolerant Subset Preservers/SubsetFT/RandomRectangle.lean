import SubsetFT.RouteTable
namespace SubsetFT.Uniform
open Std Scale Select Review Rect
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n a : Nat} {G : Rel n} {w : Cost n A} {S T : Hit.V n} {dir : Bool}

def Budgeted (dir : Bool) (G : Rel n) (w : Cost n A) (R : Hit.V n) (B : Edges n) :=
  B.length ≤ n*R.length*(2*price dir n+2) ∧ Hubs G w R B

def Success (dir : Bool) (G : Rel n) (w : Cost n A) (S T : Hit.V n)
    (a L : Nat) (R : Hit.V n) :=
  (∀ s t f l, Pick (cut G f) w s t l → Spaced [s::l] L R) ∧
    ∀ B, Budgeted dir G w R B → ∃ Z : Edges n, Z.length ≤ S.length*T.length*extra L ∧
      Covers dir (Chosen dir G w S T) (Z ++ B) ∧
      (Z ++ B).length^3 ≤ limit dir n a (S.length*T.length)

/-- Theorems 23 and 34. A uniform sample pays for two trees per
landmark and a landmark preserver. Short end repairs cover the *actual*
selected paths for all demands and vertex faults simultaneously. -/
theorem randomRectangle (pos : Positive G w) (mode : Regime dir G w)
    (proj : projects G (unit n) w) (un : Unique G w)
    (ndS : S.Nodup) (ndT : T.Nodup) (hp : 0 < S.length*T.length) (a : Nat) :
    let L := cutoff n (S.length*T.length) n
    (∀ R, ∃ B, Budgeted dir G w R B) ∧
      Likely n (sampleSize n a L) (n^a) (Success dir G w S T a L) := by
  intro L
  have sl := ndS.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  have tl := ndT.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl tl
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left hp) tl
  obtain ⟨hl,le,h,low⟩ := rounded hp (Nat.mul_le_mul sl tl)
  obtain ⟨P,simple,count,all⟩ := table pos un
  refine ⟨hubs pos mode,?_⟩
  apply (simultaneous (a:=a) (positiveRef pos) hn (Nat.min_le_left _ _) P simple count hl
    (fit hl)).imp
  intro R e ok
  refine ⟨?_,?_⟩
  · intro s t f l p q hq
    have eq : q = s::l := by simpa using hq
    exact ok.1 q (eq.symm ▸ all s t f l p)
  intro B b
  obtain ⟨Z,lz,pr⟩ := rectangle pos proj b.2 ok.2 S T
  refine ⟨Z,lz,includeUnion un pr,charge hl le h low (mem.mp e).2 ?_⟩
  rw [List.length_append]
  exact Nat.add_le_add lz b.1

theorem bound (pos : Positive G w) (mode : Regime dir G w)
    (proj : projects G (unit n) w) (un : Unique G w)
    (ndS : S.Nodup) (ndT : T.Nodup) :
    ∃ D, Covers dir (Chosen dir G w S T) D ∧
      D.length^3 ≤ limit dir n 1 (S.length*T.length) := by
  by_cases hp : 0 < S.length*T.length
  · by_cases hn : 1 < n
    · obtain ⟨each,good⟩ := randomRectangle pos mode proj un ndS ndT hp 1
      obtain ⟨R,_,_,k⟩ := someGood good (by simpa)
      obtain ⟨B,b⟩ := each R
      obtain ⟨Z,_,cov,lim⟩ := k B b
      exact ⟨_,cov,lim⟩
    have small : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
    have no : ∀ i, ¬G i i := by
      cases dir with
      | true => exact fun _ e => mode.1 rfl e ⟨_,.nil⟩
      | false => exact (mode.2 rfl).1
    refine ⟨[],?_,Nat.zero_le _⟩
    intro i j h
    obtain rfl := small i j
    exact False.elim (no _ ((projected pos mode proj S T).2.1 h))
  have empty : ∀ i j, ¬Used G w S T i j := by
    rintro i j ⟨_,_,_,_,hs,ht,_⟩
    exact hp (Nat.mul_pos (List.length_pos_of_mem hs) (List.length_pos_of_mem ht))
  exact ⟨[],fun _ _ h => False.elim (h.elim (empty _ _) (fun g => empty _ _ g.2)),Nat.zero_le _⟩

/-- One selector chosen on the input graph before any sample, demands
or failures. The deterministic bound includes empty and singleton cases. -/
theorem selectedRectangle (mode : Regime dir G (unit n)) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive G W ∧ Regime dir G W ∧ projects G (unit n) W ∧ Unique G W ∧
      (∀ H, Sub H G → Consistent (Pick H W)) ∧
      ∀ S T : Hit.V n, S.Nodup → T.Nodup →
        let H := Chosen dir G W S T
        (dir = false → Symm H) ∧ Preserves G H (unit n) (productPairs S T) (single true true) ∧
        ∃ D, Covers dir H D ∧ D.length^3 ≤ limit dir n 1 (S.length*T.length) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,proj,un,c⟩ := theorem11 (Rect.positive G)
  have r : Regime dir G W := ⟨mode.1,fun h => ⟨(mode.2 h).1,sy (mode.2 h).2⟩⟩
  refine ⟨B,z,ad,le,sc,W,p,r,proj,un,c,?_⟩
  intro S T ndS ndT H
  obtain ⟨sym,pr⟩ := projected p r proj S T
  exact ⟨sym,pr,bound p r proj un ndS ndT⟩
end SubsetFT.Uniform
