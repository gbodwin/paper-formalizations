import SubsetFT.Paper23
import SubsetFT.Paper14
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

/-- Lines 385–386 and 664–665, with ordered S × T endpoints. For
Theorem 14 put T=S. Failure is required to occur on the intact list. -/
def printed (G : Rel n) (w : Cost n A) (S T : Hit.V n) : Rel n :=
  fun i j => ∃ s t x k l, s ∈ S ∧ t ∈ T ∧ Pick G w s t k ∧ x ∈ s::k ∧
    Pick (cut G (.vertex x)) w s t l ∧ Arc s l i j

def original (G : Rel n) (w : Cost n A) (S T : Hit.V n) : Rel n :=
  fun i j => ∃ s t k, s ∈ S ∧ t ∈ T ∧ Pick G w s t k ∧ Arc s k i j

def close (d : Bool) (H : Rel n) : Rel n :=
  fun i j => H i j ∨ d = false ∧ H j i

def patched (G : Rel n) (w : Cost n A) (S T : Hit.V n) : Rel n :=
  fun i j => printed G w S T i j ∨ original G w S T i j

/-- Adding just the intact paths accounts for *every* remaining
single vertex fault. No assumption that all demands are reachable. -/
theorem exactUnion (pos : Positive G w) (un : Unique G w) (S T : Hit.V n) :
    patched G w S T = Used G w S T := by
  funext i j
  apply propext
  constructor
  · rintro (⟨r,z,x,k,m,h,g,_,_,p,e⟩|⟨r,z,k,h,g,⟨a,q,best⟩,e⟩)
    · exact ⟨r,z,.vertex x,m,h,g,rfl,p,e⟩
    · have sub : Sub G (cut G .ok) := fun _ _ f => ⟨f,trivial⟩
      exact ⟨r,z,.ok,k,h,g,trivial,⟨a,changeGraph sub q,best.1.mono sub,
        fun _ y => best.2 (y.mono (cutSub _ _))⟩,e⟩
  rintro ⟨r,z,f,m,h,g,hf,p,e⟩
  cases f with
  | edge | pair => simp [single] at hf
  | ok =>
    obtain ⟨a,q,best⟩ := p
    exact .inr ⟨r,z,m,h,g,⟨a,changeGraph (cutSub _ _) q,best.1.mono (cutSub _ _),
      fun _ y => best.2 (y.mono (fun _ _ f => ⟨f,trivial⟩))⟩,e⟩
  | vertex x =>
    obtain ⟨k,orig⟩ := Suffix.original pos p
    by_cases mem : x ∈ r::k
    · exact .inl ⟨r,z,x,k,m,h,g,orig,mem,p,e⟩
    · exact .inr ⟨r,z,k,h,g,orig,(Suffix.unaffected un orig p mem).symm ▸ e⟩

theorem rectangles (pos : Positive G w) (un : Unique G w) (S T : Hit.V n) (d : Bool) :
    close d (patched G w S T) = Chosen d G w S T := by
  rw [exactUnion pos un];rfl

theorem subsets (pos : Positive G w) (un : Unique G w) (S : Hit.V n) :
    close false (patched G w S S) = Draw.preserved G w S := by
  have f : single true true (n:=n) = single false true := by
    funext x;cases x <;> simp [single]
  rw [exactUnion pos un]
  funext i j
  simp [Draw.preserved,close,Draw.Full,Used,f]

/-- Exact criterion in the unique metric. Among subgraphs already
containing the printed arcs it suffices, and is necessary, to keep every
intact selected arc. Necessity is for this metric before projection. -/
theorem criterion (pos : Positive G w) (un : Unique G w) (sub : Sub H G)
    (keep : Sub (printed G w S T) H) :
    Preserves G H w (productPairs S T) (single true true) ↔ Sub (original G w S T) H := by
  constructor
  · rintro pr i j ⟨r,z,k,h,g,p,e⟩
    have go : ∀ b, Within G w r z b → Within H w r z b := by
      rintro b ⟨a,q,le⟩
      obtain ⟨c,y,lim⟩ := (pr.2 .ok trivial r z ⟨h,g⟩ b).mp
        ⟨a,q.mono (fun _ _ f => ⟨f,trivial⟩),le⟩
      exact ⟨c,y.mono (cutSub _ _),lim⟩
    exact arcIn (force un (fun _ _ f => f) sub p go).choose_spec.1 e
  intro orig
  have all : Sub (Used G w S T) H := by
    rw [← exactUnion pos un]
    exact fun _ _ h => h.elim (fun f => keep f) (fun f => orig f)
  apply preserves_of_route sub
  rintro f hf r z ⟨h,g⟩ b ⟨c,q,le⟩
  obtain ⟨k,a,y,best⟩ := existsPick (G := cut G f) (fun _ _ e => pos e.1) q
  refine ⟨a,list_to_walk (routeOn y ?_),Std.le_trans (best.2 q) le⟩
  exact fun _ _ e => ⟨all ⟨r,z,f,k,h,g,hf,⟨a,y,best⟩,e⟩,(arcIn y e).2⟩

end SubsetFT.OnPath
