import SubsetFT.SuffixCore
namespace SubsetFT.Suffix
open Std Scale Select Review Rect Uniform
variable {n L : Nat} {s t x i j : Fin n} {G : Rel n} {l k S T R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {dir : Bool}

def Union (G : Rel n) (w : Cost n A) (S T R : Hit.V n) (L : Nat) : Rel n :=
  fun i j => H₁ G w (S ++ R) i j ∨ H₂ G w S T L i j

theorem shortIn (pr : projects G (unit n) w) (hs : s ∈ S) (ht : t ∈ T)
    (orig : Pick G w s t k) (mem : x ∈ s::k) (now : Pick (cut G (.vertex x)) w s t l)
    (short : l.length ≤ L) (e : (i,j) ∈ steps s l) : H₂ G w S T L i j := by
  have r := nearWhenShort pr orig now mem short
  exact ⟨s,t,hs,ht,x,k,l,orig,mem,r.2,now,by rwa [tailEdges,Nat.sub_eq_zero_of_le short,List.drop_zero]⟩

/-- ICALP lines 673–681. A hit in the *last window* of the replacement
route gives its selected prefix and a short suffix. Only the near faults
use the second graph. -/
theorem longIn (pos : Positive G w) (pr : projects G (unit n) w) (un : Unique G w)
    (hs : s ∈ S) (ht : t ∈ T) (orig : Pick G w s t k) (mem : x ∈ s::k)
    (now : Pick (cut G (.vertex x)) w s t l) (long : L < l.length)
    (hit : Spaced [s::l] L R) (e : (i,j) ∈ steps s l) : Union G w S T R L i j := by
  obtain ⟨r,a,c,hr,_,le,eq,p,q,z⟩ := lastMark now long hit
  rw [z] at e
  rcases List.mem_append.mp e with h|h
  · exact .inl (prefixPart (List.mem_append_left _ hs) (List.mem_append_right _ hr) p h)
  by_cases near : Within G (unit n) x t L
  · exact .inr ⟨s,t,hs,ht,x,k,l,orig,mem,near,now,tailSub eq (Nat.le_of_lt le) z h⟩
  have intact := farIntact pos pr un q near (Nat.le_of_lt le)
  exact .inl (treePart (List.mem_append_right _ hr) intact h)

theorem inclusion (pos : Positive G w) (pr : projects G (unit n) w) (un : Unique G w)
    (hit : ∀ s t f l, Pick (cut G f) w s t l → Spaced [s::l] L R) :
    Sub (Used G w S T) (Union G w S T R L) := by
  rintro i j ⟨s,t,f,l,hs,ht,hf,p,e⟩
  have h := stepsMem e
  cases f with
  | ok =>
    obtain ⟨a,q,b⟩ := p
    have orig : Pick G w s t l := ⟨a,changeGraph (cutSub _ _) q,b.1.mono (cutSub _ _),
      fun _ r => b.2 (r.mono (fun _ _ g => ⟨g,trivial⟩))⟩
    exact .inl (treePart (List.mem_append_left _ hs) orig h)
  | edge | pair => simp [single] at hf
  | vertex x =>
    obtain ⟨k,orig⟩ := original pos p
    by_cases mem : x ∈ s::k
    · by_cases short : l.length ≤ L
      · exact .inr (shortIn pr hs ht orig mem p short h)
      exact longIn pos pr un hs ht orig mem p (Nat.lt_of_not_ge short) (hit _ _ _ _ p) h
    have eq := unaffected un orig p mem
    subst k
    exact .inl (treePart (List.mem_append_left _ hs) orig h)

omit [Scale A] in
theorem sub : Sub (Union G w S T R L) G := by
  rintro i j (e|e)
  · exact subCore e
  obtain ⟨_,_,_,_,_,_,_,⟨_,p,_⟩,h⟩ := genuine e
  exact (arcIn p h).1

def bill (dir : Bool) (n s t r L : Nat) :=
  n*(s+r)*(2*price dir n+2) + s*t*(L*L)

theorem count (pos : Positive G w) (mode : Regime dir G w)
    (pr : projects G (unit n) w) (un : Unique G w) (S T R : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ bill dir n S.length T.length R.length L ∧
      ∀ i j, (i,j) ∈ D ↔ Union G w S T R L i j := by
  obtain ⟨A,k,mem⟩ := coreCount pos un mode (S ++ R)
  obtain ⟨B,l,suf⟩ := suffixCount pr un S T L
  rw [List.length_append] at k
  exact ⟨A ++ B,by rw [List.length_append];exact Nat.add_le_add k l,
    fun i j => by rw [List.mem_append,mem,suf];rfl⟩
end SubsetFT.Suffix
