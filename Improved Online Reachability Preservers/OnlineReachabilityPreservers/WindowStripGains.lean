import OnlineReachabilityPreservers.WindowStripSteps

/-! A positive charge is an actual crossing. Its two components
determine the main row and force a second crossing on the same gap. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Layout
open scoped Classical
variable {N d : ℕ} [NeZero d] [Nontrivial (ZMod d)]

def cost : Row N d → Row N d → Vtx N d → Vtx N d → ℤ
  | .inl _,_,_,_ => 0
  | .inr e,i,x,y => costAt e i x y

def aux : Row N d → Prop
  | .inl _ => False
  | .inr _ => True

def right : Row N d → Bool
  | .inl _ => false
  | .inr a => parity a.1

variable {a i j : Row N d} {x y u v : Vtx N d}

theorem hit_iff (e : Support N d) (g : Copy N d) :
    0 < cost (.inr e) (.inl g) x y ↔ crosses e.1 x y ∧ line e.1 g = e := by
  simp only [cost,costAt,gain]
  split
  · exact iff_of_true (gap_pos ..) ‹_›
  exact iff_of_false (lt_irrefl _) ‹_›

theorem positive (s : Step i x y) (p : 0 < cost a i x y) :
    ∃ (e : Support N d) (g : Copy N d), a = .inr e ∧ i = .inl g ∧
      crosses e.1 x y ∧ line e.1 g = e ∧ cost a i x y = gain e.1 g := by
  cases a with
  | inl => simp [cost] at p
  | inr e =>
    cases s with
    | main g l r lt =>
      obtain ⟨a,b⟩ := (hit_iff e g).mp p
      exact ⟨e,g,rfl,rfl,a,b,by rw [cost,costAt,ite_eq_left ⟨a,b⟩]⟩
    | aux j s t g h l r lt =>
      simp only [cost,costAt] at p
      split at p
      · subst e
        omega
      omega

theorem determines (s : Step i x y) (t : Step j u v)
    (p : 0 < cost a i x y) (eq : cost a i x y = cost a j u v) : i = j := by
  obtain ⟨e,g,rfl,rfl,_,eg,lg⟩ := positive s p
  obtain ⟨f,h,ef,rfl,_,fh,lh⟩ := positive t (p.trans_eq eq)
  cases ef
  obtain ⟨l,r⟩ := gap_inj (lg.symm.trans (eq.trans lh))
  exact congrArg Sum.inl (line_inj (eg.trans fh.symm) l r)

theorem paired_hit (s : Step i x y) (p : 0 < cost a i x y) :
    ∃ b, 0 < cost b i x y ∧ right a ≠ right b ∧
      ∀ j u v, Step j u v → 0 < cost a j u v → 0 < cost b j u v → i = j := by
  obtain ⟨e,g,rfl,rfl,c,on,_⟩ := positive s p
  let f := line (other e.1) g
  have lifted : crosses f.1 x y := by
    cases s with
    | main => exact span c.1 c.2
  refine ⟨.inr f,(hit_iff f g).mpr ⟨lifted,rfl⟩,opposite _,?_⟩
  intro j u v st left right
  obtain ⟨e',h,eq,rfl,_,on',_⟩ := positive st left
  cases eq
  have h₂ := ((hit_iff f h).mp right).2
  have one := line_same.mp (on.trans on'.symm)
  have two := line_same.mp (show line (other e.1) g = line (other e.1) h from h₂.symm)
  exact congrArg Sum.inl ((arm e.1).recover (paired _) one two)

theorem some_hit (s : Step i x y) (main : ¬ aux i) : ∃ a, 0 < cost a i x y := by
  cases s with
  | main g l r lt =>
    let b : Edge N := ⟨2*l.val,by omega⟩
    exact ⟨.inr (line b g),(hit_iff _ _).mpr
      ⟨⟨le_rfl,by simp only [mark,spine,line,b];omega⟩,rfl⟩⟩
  | aux => exact (main trivial).elim

end OnlineReachabilityPreservers.WindowStrip.Layout
