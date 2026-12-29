import Pay
namespace BH.Source
open BH.Sample Finset

theorem toll {V : Type} {G F : Network V} {E : Finset (V × V)} {p D L : ℕ}
    {h : V → ℕ} {I : Finset Label} {P : Label → ℕ → V}
    (hp : 1 ≤ p) (hl : 2 ≤ L) (bound : ∀ x, h x < L) (sz : I.card = 2*p)
    (rg : ∀ j ∈ I, Rigid G (L-1) (P j) ∧ (∀ i < L, h (P j i) = i))
    (cap : PairCap I P L) (size : E.card ≤ p) (ext : Extensions G F E)
    (sol : ∀ u v c, Least G u v c → ∃ m ≤ D, Trip F u v c m) :
    L ≤ 4*D := by
  have r := potential hl bound rg cap ext sol
  rw [sz] at r
  have hbound : L ≤ 2*D+2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [r,Nat.mul_le_mul_right L size,
      congrArg (fun x => p*x) (show L-1+1=L by omega)]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨⟨_,_,low,_⟩,lev⟩ := rg j hj
  obtain ⟨m,hm,q⟩ := sol _ _ _ low
  have ne : P j 0 ≠ P j (L-1) := by
    intro eq
    have := congrArg h eq
    rw [lev 0 (by omega),lev _ (by omega)] at this
    omega
  by_cases hz : m=0
  · subst m
    have same {x y : V} {c} (u : Trip F x y c 0) : x=y := by cases u;rfl
    exact False.elim (ne (same q))
  omega

theorem weighted_application (n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (fit : 67108864*(2*p)*min (2*p) (ticks n) ≤ n^2) :
    ∃ (V : Type) (_ : Fintype V) (G : Network V), Fintype.card V = n ∧ UndirReal G ∧
      ∀ (E : Finset (V × V)) (F : Network V) (D : ℕ), E.card ≤ p → Extensions G F E →
      (∀ u v c, Least G u v c → ∃ m ≤ D, Trip F u v c m) →
      n^2 ≤ 134217728*p*ticks n*D^2 := by
  obtain ⟨L,b,hl,_,ub,_,_,V,i,G,h,I,P,card,sz,u,_,bound,rg,_,_,cap⟩ :=
    weighted_range n (2*p) hn (by omega) fit
  refine ⟨V,i,G,card,u,?_⟩
  intro E F D size ext sol
  have len := toll hp hl bound sz rg cap size ext sol
  linarith only [ub,Nat.mul_le_mul_left (4194304*(2*p))
    (Nat.mul_le_mul (min_le_right (2*p) (ticks n)) (Nat.pow_le_pow_left len 2))]

theorem chord_application (external : Cited.lemma8Statement) :
    ∃ C A : ℕ, 1 ≤ C ∧ 1 ≤ A ∧ ∀ n p : ℕ, 3 ≤ n → 1 ≤ p → C*p*ticks n ≤ n →
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop), Fintype.card V = n ∧
      ∀ H D, Finset.card H ≤ p → Shortcut E H D → n^4 ≤ A*p^3*ticks n^4*D^4 := by
  obtain ⟨B,C,hb,hc,r⟩ := chord_range external
  refine ⟨2*C,16*B^8*256^3*8*4^4,by omega,?_,?_⟩
  · change 0 < 16*B^8*256^3*8*4^4
    positivity
  intro n p hn hp fit
  obtain ⟨L,b,hl,_,ub,V,i,G,h,I,P,card,sz,_,_,_,bound,rg,zero,_,_,cap⟩ :=
    r n (2*p) hn (by omega) (by linarith only [fit])
  have z := (zero rfl).1
  refine ⟨V,i,supportNet G,card,?_⟩
  intro H D size sol
  let F := Free (fun a b => supportNet G a b ∨ (a,b) ∈ H)
  have ext : Extensions G F H := by
    rintro u v _ ⟨e,rfl⟩
    rcases e with ⟨w,g⟩|e
    · rw [← z g];exact Or.inl g
    obtain ⟨l,q⟩ := sol.1 (u,v) e
    exact Or.inr ⟨(u,v),e,Or.inl ⟨rfl,rfl⟩,l,directed_trip z q⟩
  have found : ∀ u v c, Least G u v c → ∃ m ≤ D, Trip F u v c m := by
    rintro u v c ⟨⟨l,q⟩,low⟩
    have eq {x y : V} {w m} (t : Trip G x y w m) : w=0 := by
      induction t with
      | nil => rfl
      | cons e _ ih => rw [z e,ih,zero_add]
    rw [eq q]
    obtain ⟨m,hm,d⟩ := sol.2 u v ⟨l,trip_directed q⟩
    refine ⟨m,hm,?_⟩
    clear q low hm
    induction d with
    | nil => exact .nil _
    | cons e _ ih => simpa using Trip.cons (G:=F) (a:=0) ⟨e,rfl⟩ ih
  have len := toll hp hl bound sz rg cap size ext found
  linarith only [ub,Nat.mul_le_mul_left (16*B^8*256^3*(2*p)^3*ticks n^4)
    (Nat.pow_le_pow_left len 4)]
end BH.Source
