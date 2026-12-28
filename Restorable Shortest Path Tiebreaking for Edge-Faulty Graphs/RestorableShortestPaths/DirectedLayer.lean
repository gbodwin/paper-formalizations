import RestorableShortestPaths.LowerRate

/-! Directed upward orientation of a layered graph. An ordered arc fails
in exactly the stated direction. The bridge to the undirected theory uses
the fact that the reverse of a legal upward arc cannot itself be upward. -/
namespace RestorableShortestPaths.DirectedLayer
universe u
variable {V : Type u} {G : Graph V} {h : V → ℕ} {s t : V} {p q F : Route V}

def Up (h : V → ℕ) (a : Arc V) := h a.2=h a.1+1
def Increasing (h : V → ℕ) (p : Route V) := ∀ a ∈ p, Up h a
def Legal (G : Graph V) (h : V → ℕ) (F : Route V) := Valid G F ∧ Increasing h F

def Path (G : Graph V) (h : V → ℕ) (F : Route V) (s t : V) (p : Route V) :=
  Walk G s t p ∧ Increasing h p ∧ ∀ a ∈ p, a ∉ F

def Joined (G : Graph V) (h : V → ℕ) (F : Route V) (s t : V) := ∃ p, Path G h F s t p

def Graded (G : Graph V) (h : V → ℕ) := ∀ {a b}, G.adj a b → h b ≤ h a+1

theorem level_bound (gr : Graded G h) (hw : Walk G s t p) : h t ≤ h s+p.length := by
  induction hw with
  | nil => simp
  | cons ha _ ih => have := gr ha; simp only [List.length_cons]; omega

theorem increasing_iff (gr : Graded G h) (hw : Walk G s t p) :
    Increasing h p ↔ h t=h s+p.length := by
  induction hw with
  | nil => simp [Increasing]
  | @cons s v t p ha hw ih =>
    simp only [Increasing,List.forall_mem_cons] at ih ⊢
    change (h v=h s+1 ∧ _) ↔ _
    rw [ih,List.length_cons]
    have := gr ha; have := level_bound gr hw
    omega

theorem nonswap {a : Arc V} (hh : Up h a) : ¬ Up h a.swap := by
  unfold Up at *
  simp only [Prod.fst_swap,Prod.snd_swap]
  omega

theorem physical (leg : Legal G h F) :
    Path G h F s t p ↔ Walk (G.without F) s t p ∧ Increasing h p := by
  constructor
  · rintro ⟨hw,inc,free⟩
    refine ⟨hw.transfer (fun a ha => ?_),inc⟩
    refine (Graph.without_adj _).mpr ⟨hw.mem_adj ha,?_⟩
    intro e he eq
    rcases eq with eq|eq
    · exact free a ha ((show a=e from eq).symm ▸ he)
    · exact nonswap (leg.2 e he) (eq ▸ inc a ha)
  · rintro ⟨hw,inc⟩
    refine ⟨hw.mono (G.without_sub _),inc,?_⟩
    intro a ha hm
    exact ((Graph.without_adj F).mp (hw.mem_adj ha)).2 a hm (Or.inl rfl)

theorem Path.append {x y z : V} {a b : Route V}
    (hx : Path G h F x y a) (hy : Path G h F y z b) : Path G h F x z (a++b) := by
  exact ⟨hx.1.append hy.1,List.forall_mem_append.mpr ⟨hx.2.1,hy.2.1⟩,
    List.forall_mem_append.mpr ⟨hx.2.2,hy.2.2⟩⟩

noncomputable def select (G : Graph V) (h : V → ℕ) (ρ : Family V) : Family V := by
  classical
  exact fun F s t => if Joined G h F s t then ρ F s t else []

theorem selected {ρ : Family V} {f : ℕ} (gr : Graded G h) (hr : RPTS G f ρ)
    (leg : Legal G h F) (bud : F.length≤f) (yes : Joined G h F s t) :
    select G h ρ F s t=ρ F s t ∧ Path G h F s t (ρ F s t) ∧
      ∀ q, Path G h F s t q → (ρ F s t).length ≤ q.length := by
  obtain ⟨q,hq⟩ := yes
  have hqw := ((physical leg).mp hq).1
  have opt := (hr F leg.1 bud).hit hqw.reach
  have hlen := opt.min _ hqw
  have hw := opt.walk.mono (G.without_sub _)
  have hl := level_bound gr hw
  have de := (increasing_iff gr hq.1).mp hq.2.1
  refine ⟨by simp [select,show Joined G h F s t from ⟨q,hq⟩],?_,?_⟩
  · exact (physical leg).mpr ⟨opt.walk,(increasing_iff gr hw).mpr (by omega)⟩
  · exact fun r hp => opt.min _ ((physical leg).mp hp).1

structure Properties (G : Graph V) (h : V → ℕ) (f : ℕ) (π : Family V) : Prop where
  hit : ∀ {F}, Legal G h F → F.length≤f → ∀ {s t}, Joined G h F s t →
    Path G h F s t (π F s t) ∧ ∀ q, Path G h F s t q → (π F s t).length ≤ q.length
  miss : ∀ {F}, Legal G h F → F.length≤f → ∀ {s t}, ¬Joined G h F s t → π F s t=[]
  consistent : ∀ {F}, Legal G h F → F.length≤f → ∀ {s t u v} {a b c},
    Path G h F s u a → Path G h F u v b → Path G h F v t c →
    π F s t=a++b++c → π F u v=b
  stable : ∀ {F}, Legal G h F → F.length<f → ∀ e, G.adj e.1 e.2 → Up h e →
    ∀ s t, e ∉ π F s t → π F s t=π (e::F) s t
  ext : ∀ {F F'}, Legal G h F → Legal G h F' → F.length≤f → F'.length≤f →
    (∀ e, e ∈ F ↔ e ∈ F') → π F=π F'

theorem properties {ρ : Family V} {f : ℕ} (gr : Graded G h) (hr : RPTS G f ρ)
    (hc : FamilyConsistent G f ρ) (hs : Stable G f ρ) (hi : SetIndexed G f ρ) :
    Properties G h f (select G h ρ) := by
  classical
  constructor
  · intro F leg bud s t hj
    obtain ⟨eq,hm,hh⟩ := selected gr hr leg bud hj
    exact eq.symm ▸ And.intro hm hh
  · intro F _ _ s t hn
    simp [select,hn]
  · intro F leg bud s t u v a b c ha hb hcc eq
    have hst : Joined G h F s t := ⟨_,(ha.append hb).append hcc⟩
    simp only [select,ite_eq_left hst] at eq
    simp only [select,ite_eq_left (show Joined G h F u v from ⟨_,hb⟩)]
    exact hc F leg.1 bud ((physical leg).mp ha).1 ((physical leg).mp hb).1
      ((physical leg).mp hcc).1 eq
  · intro F leg bud e he up s t ha
    by_cases hj : Joined G h F s t
    · obtain ⟨eq,hp,_⟩ := selected gr hr leg (by omega) hj
      rw [eq] at ha
      have av : Avoids (ρ F s t) e := ⟨ha,fun he' => nonswap up (hp.2.1 _ he')⟩
      have hh := hs F leg.1 bud e he s t av
      have hj' : Joined G h (e::F) s t := ⟨_,hp.1,hp.2.1,fun a hm ha' =>
        (List.mem_cons.mp ha').elim (fun eq => ha (eq ▸ hm)) (hp.2.2 a hm)⟩
      simpa only [select,ite_eq_left hj,ite_eq_left hj'] using hh
    · have hj' : ¬Joined G h (e::F) s t := by
        rintro ⟨r,hw,inc,free⟩
        exact hj ⟨r,hw,inc,fun a ha h => free a ha (List.mem_cons_of_mem _ h)⟩
      simp [select,hj,hj']
  · intro F F' leg leg' bud bud' hm
    have graphEq : G.without F=G.without F' := by
      ext x y
      simp only [Graph.without_adj]
      exact and_congr_right fun _ => forall_congr' fun a => imp_congr_left (hm a)
    have rEq := hi F F' leg.1 bud leg'.1 bud' graphEq
    funext s t
    have paths (r : Route V) : Path G h F s t r ↔ Path G h F' s t r := by
      simp only [Path,hm]
    by_cases hj : Joined G h F s t
    · obtain ⟨r,hr⟩ := hj
      simp [select,rEq,show Joined G h F s t from ⟨r,hr⟩,show Joined G h F' s t from ⟨r,(paths r).mp hr⟩]
    · have hj' : ¬Joined G h F' s t := fun ⟨r,hr⟩ => hj ⟨r,(paths r).mpr hr⟩
      simp [select,hj,hj']

end RestorableShortestPaths.DirectedLayer
