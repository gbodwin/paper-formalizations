import RoundShift
import RoundChord
namespace BH.Source
open BH.Sample Finset
open Classical
variable {V : Type} {G : Network V} {K : ℝ} {P : ℕ → V} {m : ℕ}

def Preserves (G : Network V) (K : ℝ) := ∀ u v w l, Route G u v w l → MinCost G u v w →
      Route (lifted4 G K) u v (w+l.length*K) l ∧
      ∀ s d, Route (lifted4 G K) u v d s → d ≤ w+l.length*K →
        d = w+l.length*K ∧ Route G u v w s

theorem lifted_rigid (pres : Preserves G K) (rg : Rigid G m P) :
    Rigid (lifted4 G K) m P := by
  obtain ⟨edges,c,low,uniq⟩ := rg
  have min := least_iff.mp low
  obtain ⟨l,pl⟩ := min.1
  obtain ⟨best,all⟩ := pres _ _ _ _ pl min
  refine ⟨?_,c+l.length*K,least_iff.mpr ⟨⟨_,best⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨w,e⟩ := edges i hi
    exact ⟨w+K,w,Or.inl e,rfl⟩
  · intro d s r
    exact (le_total d (c+l.length*K)).elim (fun h => (all s d r h).1.ge) id
  intro x i j a b u v e
  obtain ⟨left,p,plen⟩ := trip_route u
  obtain ⟨right,q,qlen⟩ := trip_route v
  have r := (all _ _ (join p q) e.le).2
  cases q with
  | nil =>
    simp only [List.append_nil] at r
    rw [← plen,← qlen]
    exact uniq _ _ _ _ _ (route_trip r) (.nil _) (add_zero _)
  | @cons x y z w t l' e' q' =>
    obtain ⟨w₁,w₂,h₁,h₂,eq⟩ := cut r
    rw [← plen,← qlen]
    exact uniq _ _ _ _ _ (route_trip h₁) (route_trip h₂) eq.symm

def UndirReal (G : Network V) := Single G ∧
  ∀ u v c, G u v c → G v u c ∧ u ≠ v ∧ 0 < c

theorem lifted_undir {h : V → ℕ} (up : Increases G h) (sg : Single G) (nn : Nonneg G)
    (pos : 0 < K) : UndirReal (lifted4 G K) := by
  constructor
  · rintro u v w d ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · rw [sg ha hb]
    · have := up ha;have := up hb;omega
    · have := up ha;have := up hb;omega
    rw [sg ha hb]
  rintro u v w ⟨c,hc,rfl⟩
  have non : 0 ≤ c := hc.elim (fun e => nn e) (fun e => nn e)
  refine ⟨⟨_,hc.symm,rfl⟩,?_,by linarith⟩
  rintro rfl
  have := up (hc.elim id id)
  omega

def SymGrid (n p L b : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : Network V) (h : V → ℕ)
    (I : Finset Label) (P : Label → ℕ → V),
    Fintype.card V = n ∧ I.card = p ∧ UndirReal G ∧
    (∀ u v c, G u v c → h v = h u+1 ∨ h u = h v+1) ∧
    (∀ v, h v < L) ∧
    (∀ a ∈ I, Rigid G (L-1) (P a) ∧ (∀ i < L, h (P a i) = i)) ∧
    Set.InjOn (fun a => (P a 0,P a (L-1))) I ∧
    (∀ x s, s < L → ∀ T ⊆ I, (∀ j ∈ T, P j s = x) → T.card ≤ b) ∧
    ∀ x y s z, 0 < z → s+z < L → ∀ T ⊆ I,
      (∀ j ∈ T, P j s = x ∧ P j (s+z) = y) → T.card*z ≤ L

theorem sym_grid {n p L b : ℕ} (grid : GridFamily n p L b false) : SymGrid n p L b := by
  obtain ⟨V,inst,G,h,I,P,cnt,labels,nn,sg,up,bound,rg,_,inj,load⟩ := grid
  obtain ⟨K,hk,pres⟩ := symmetrize_uniform up nn
  refine ⟨V,inst,lifted4 G K,h,I,P,cnt,labels,lifted_undir up sg nn hk,?_,bound,
    fun a ha => ⟨lifted_rigid pres (rg _ ha).1,(rg _ ha).2⟩,inj,load⟩
  rintro u v c ⟨_,e,_⟩
  exact e.imp (fun h => up h) (fun h => up h)

theorem original_weighted (n p T : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (log : Real.log n ≤ T) (enough : T^3 ≤ p) (fit : 4194304*p*T ≤ n^2) :
    ∃ H b : ℕ, 2 ≤ H ∧ p*T*H^2 ≤ n^2 ∧ n^2 ≤ 4194304*p*T*H^2 ∧
      b*n ≤ 16384*H*p ∧ SymGrid n p H b := by
  obtain ⟨H,b,a,l,u,c,g⟩ := rounded4 n p T hn hp ht log enough fit
  exact ⟨H,b,a,l,u,c,sym_grid g⟩
end BH.Source
