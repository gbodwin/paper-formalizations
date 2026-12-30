import MatchingReserve
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}
open Offline Three Forest Forest.Vertex
variable {s : List Row} {D : Pad} {N b : Nat} {u v : List Nat}

theorem ratio {J C : Nat} (size : N≤n) (upper : T≤C*(N*b)) (lower : N≤J^2) :
    (T*(2*N))^2 ≤ n^3*((2*C)*(J*b))^2 := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2*N) upper) 2)
  have rearrange : (C*(N*b)*(2*N))^2=(N^3*N)*((2*C)*b)^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  rw [rearrange]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left size 3) lower))
  apply Nat.le_of_eq
  simp only [Nat.mul_pow]
  ac_rfl

/-- Core graph, padded queries, fractional branch incidence bound and
integral objective inequality with both denominators cleared. -/
structure Certificate (n p T K N b : Nat) (s : List Row) (D : Pad) : Prop where
  board : Uniform s N b
  positive : 0<b
  reserve : Strong.H30.Simple (2*(n/4)) D
  distinct : (demands N D).Nodup
  budget : (demands N D).length=p
  vertices : (nodes N).length+2*(n/4)≤n
  prices : (slots N).length=2*N
  valid : ∀ x y, EdgeOf s x y → x∈nodes N ∧ y∈nodes N
  serves : ∀ d∈demands N D, ∃ k, Travel (extendGraph (EdgeOf s) D) d.1 d.2 k
  branches : ∀ r∈s, Travel (extendGraph (EdgeOf s) D) (.inl (src r.c)) (.inl (dst r.c)) 5
  fractional : ∀ c∈List.range N, mass s Row.c c=b ∧
    ∀ x y, count s (fun r => r.c=c ∧ Uses r x y) ≤ 1
  integral : ∀ u v, (∀ d∈demands N D, ∃ k, Travel (extendGraph (Forest.Sub s u v) D) d.1 d.2 k) →
    (T*(slots N).length)^2 ≤ n^3*((4096000*(27+2*K))*((u.length+v.length)*b))^2

theorem theorem65Core {K : Nat} (hn : 40≤n) (large : 1024000*(n/20)≤M n)
    (pay : n/20≤p) (fit : p≤(n/4)^2) (range : p≤K*M n)
    (opt : Opt n p T) :
    ∃ s b D, Certificate n p T K (n/20) b s D := by
  obtain ⟨s,b,a,pb,r⟩ := core hn large
  obtain ⟨D,j,nd,len⟩ := padding pay fit
  obtain ⟨w,e⟩ := Forest.fractional a.induced a.nd a.regular
  obtain ⟨cost,num⟩ := counts (n/20)
  refine ⟨s,b,D,a,pb,j,nd,len,by omega,cost,fun _ _ => inside a,serve.mpr ?_,
    fun _ i => lift (w _ i),e,?_⟩
  · intro c m
    have x := a.regular c m
    have pos : 0<(select s (fun i => i.c=c)).length := Nat.lt_of_lt_of_eq pb x.symm
    cases eq : select s (fun i => i.c=c) with
    | nil => rw [eq] at pos;contradiction
    | cons i l =>
      have z : i∈select s (fun i => i.c=c) := eq.symm ▸ List.mem_cons_self
      obtain ⟨h,rfl⟩ := sel.mp z
      exact ⟨5,w _ h⟩
  intro u v ok
  have lb := Forest.integral a.induced List.nodup_range (serve.mp ok)
  rw [List.length_range] at lb
  have ub := Nat.le_trans (threshold (by omega) opt range) (Nat.mul_le_mul_left _ r)
  rw [← Nat.mul_assoc] at ub
  have q := ratio (show n/20≤n by omega) ub lb
  rw [cost]
  have eq : 2*((27+2*K)*2048000)=4096000*(27+2*K) := by omega
  rw [eq] at q
  exact q
end Bridge.Clean.Matching
