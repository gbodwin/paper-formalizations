import OpponentIndifference.Primitive
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P x y : ℝ} {S : Set ℝ}

theorem Close.nhds (h : R.Close P x y) : ∀ᶠ z in 𝓝 y, R.Close P x z := by
  have c : Continuous (R.d x) := R.dc.comp (continuous_const.prodMk continuous_id)
  exact (continuousAt_const.eventually_lt c.continuousAt h.1).and
    (c.continuousAt.eventually_lt continuousAt_const h.2)

/-- A pair tied on the whole intersection of their close neighborhoods ties everywhere. -/
theorem flat (p : 0 < P) (t : R.d x y = 0)
    (h : ∀ z, R.Close P x z → R.Close P y z → R.d x z = 0 ∧ R.d y z = 0) :
    ∀ z, R.d x z = 0 ∧ R.d y z = 0 := by
  let A := {z | R.d x z = 0} ∩ {z | R.d y z = 0}
  have c (w : ℝ) : Continuous (R.d w) := R.dc.comp (continuous_const.prodMk continuous_id)
  have hc : IsClosed A := (isClosed_eq (c x) continuous_const).inter
    (isClosed_eq (c y) continuous_const)
  have ho : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    change R.d x z = 0 ∧ R.d y z = 0 at hz
    have u : R.Close P x z := by simp [Close,hz.1,p]
    have v : R.Close P y z := by simp [Close,hz.2,p]
    exact (u.nhds.and v.nhds).mono fun w hw => h w hw.1 hw.2
  have full := IsClopen.eq_univ (s := A) ⟨hc,ho⟩ ⟨y,t,R.diag y⟩
  exact fun z => show z ∈ A from full.symm ▸ mem_univ z

theorem LocalOI.witness (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ)
    (t : R.d x y = 0) :
    ∃ z, R.Close P x z ∧ R.Close P y z ∧ ¬ (R.d x z = 0 ∧ R.d y z = 0) := by
  by_contra! hn
  have all := flat p t hn
  have cl (z : ℝ) : R.Close P x z := by simp [Close,(all z).1,p]
  apply nt
  intro u _ v _
  refine (flat (x := u) (y := u) p (R.diag u) ?_ v).1
  intro z uz _
  obtain ⟨a,b,e,k,m,n,o⟩ := triple p (cl u) (cl z) uz
  have r := (h a b e k).lemma6 m n o
  have eq : R.d u z = 0 := by linarith [(all u).1,(all z).1]
  exact ⟨eq,eq⟩

theorem LocalOI.row (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ)
    (t : R.Close P x y) : R.K x x = R.K x y := by
  by_cases e : R.d x y = 0
  · obtain ⟨z,xz,yz,m⟩ := h.witness p nt e
    obtain ⟨a,b,ab,k,hx,hy,hz⟩ := triple p t xz yz
    exact (h a b ab k).row (fun f => m ⟨f x hx z hz,f y hy z hz⟩) hx hy
  obtain ⟨a,b,ab,k,hx,hy,_⟩ := triple p t t (R.reflClose p y)
  exact (h a b ab k).lemma4 hx hy e

theorem LocalOI.constant (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ) :
    R.PK P := by
  have eq (a b : ℝ) (ab : a ≤ b) : R.K a a = R.K b b :=
    R.chain p (Q := fun x y => R.K x x = R.K y y) (fun x y _ t =>
      (h.row p nt t).trans ((R.kc x y).trans (h.row p nt t.flip).symm))
        (fun _ _ _ _ _ => Eq.trans) ab
  refine ⟨R.K 0 0,fun x y t => ?_⟩
  rw [← h.row p nt t]
  exact (le_total x 0).elim (eq x 0) (fun a => (eq 0 x a).symm)

theorem lemma12 (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ)
    (i : R.OI S) : R.KConst S := by
  by_cases e : R.Trivial S
  · obtain ⟨k,hk⟩ := h.constant p nt
    exact ⟨k,fun x hx y hy => hk x y (by simp [Close,e x hx y hy,p])⟩
  exact i.lemma5 e

theorem Trivial.zero (t : R.Trivial univ) (x u y v : ℝ) : R.gain x u y v = 0 := by
  rw [R.lemma1,t u trivial v trivial,t x trivial y trivial,sub_zero,mul_zero]

theorem Trivial.ps (t : R.Trivial univ) (P : ℝ) : R.PS P :=
  ⟨fun _ _ _ => 0,fun x u y δ _ _ => t.zero x u y (y+δ)⟩

theorem PS.oi (h : R.PS P) : R.POI P := by
  obtain ⟨g,hg⟩ := h
  exact ⟨fun x u => g x u 0,fun x u y a b => by simpa using hg x u y 0 a (by simpa)⟩

theorem sufficient (s : R.PSep P) (k : R.PK P) : R.POI P := by
  obtain ⟨f,_,hf⟩ := s
  obtain ⟨c,hc⟩ := k
  refine ⟨fun x u => c*(f u - f x),fun x u y a b => ?_⟩
  rw [R.lemma1,hc x y a,hf x y a,hf u y b]
  ring

theorem theorem7 (p : 0 < P) (nt : ¬ R.Trivial univ) :
    R.LocalOI P ↔ R.PSep P ∧ R.PK P := by
  refine ⟨fun h => ?_,fun h => (sufficient h.1 h.2).localOI⟩
  obtain ⟨f,m,b,_⟩ := lemma11 p h
  exact ⟨⟨f,m,b⟩,h.constant p nt⟩

theorem lemma16 (p : 0 < P) : R.POI P ↔ R.LocalOI P := by
  refine ⟨POI.localOI,fun h => ?_⟩
  by_cases t : R.Trivial univ
  · exact (t.ps P).oi
  exact (theorem7 p t).mp h |>.elim sufficient

theorem theorem2 (p : 0 < P) (nt : ¬ R.Trivial univ) :
    R.POI P ↔ R.PSep P ∧ R.PK P := (lemma16 p).trans (theorem7 p nt)
end OpponentIndifference.System
