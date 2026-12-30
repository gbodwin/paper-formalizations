import OriginFinite
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

variable {m : Nat} {v : Nat → V} {e : Nat → P} {r : P}

def Rising (E : Edge P V) (m : Nat) (v : Nat → V) (e : Nat → P) :=
  ∀ i j, i<j → j<m → e i=e j → E (e i) (v i) (v j)

theorem shorten (o : Orders E) (w : Walk E A r m v e) (g : Rising E m v e)
    {i j : Nat} (lt : i<j) (le : j≤m)
    (cause : v i=v j ∨ (j<m ∧ e i=e j)) :
    ∃ n u a, n<m ∧ Walk E A r n u a ∧ Rising E n u a := by
  let ix := fun t => if t<i then t else t+(j-i)
  let u := fun t => if t≤i then v t else v (ix t)
  let a := fun t => e (ix t)
  let n := m-(j-i)
  have step : ∀ t, t<n → ix t<m := by intro t b;unfold n at b;unfold ix;split <;> omega
  have first : u 0=v 0 := by simp [u]
  have last : u n=v m := by
    unfold u
    split
    · have h : j=m := by unfold n at *;omega
      rw [show n=i by unfold n;omega,←h]
      exact cause.resolve_right (by omega)
    rw [show ix n=m by unfold ix n at *;split <;> omega]
  have river : E r (u 0) (u n) := by rw [first,last];exact w.river
  have positive : 0<n := by
    by_cases hz : n=0
    · rw [hz] at river;exact False.elim (o.irr river)
    omega
  refine ⟨n,u,a,by unfold n;omega,⟨positive,river,?_,fun t b => w.prior _ (step t b),
    fun t b => w.diff _ (step t b)⟩,?_⟩
  · intro t b
    rcases Nat.lt_trichotomy t i with f|f|f
    · simpa [a,u,ix,f,Nat.le_of_lt f,show t+1≤i by omega] using w.step t (by unfold n at b;omega)
    · subst t
      have h : j<m := by unfold n at b;omega
      have u' : E (e j) (v i) (v (j+1)) := by
        rcases cause with eq|⟨_,eq⟩
        · rw [eq];exact w.step j h
        have p := g i j lt h eq
        rw [eq] at p
        exact o.trans p (w.step j h)
      simpa [a,u,ix,show ¬i+1≤i by omega,show ¬i+1<i by omega,
        show i+(j-i)=j by omega,show i+1+(j-i)=j+1 by omega] using u'
    simpa [a,u,ix,show ¬t<i by omega,show ¬t≤i by omega,show ¬t+1<i by omega,
      show ¬t+1≤i by omega,show t+1+(j-i)=t+(j-i)+1 by omega]
      using w.step (t+(j-i)) (by unfold n at b;omega)
  intro b c bc cn eq
  have rep : ∀ t, t<n → ∃ l, l<m ∧ v l=u t ∧ e l=a t ∧
      (l=ix t ∨ (l=i ∧ t=i)) := by
    intro t tn
    by_cases e' : t=i
    · subst t
      have idn : ix i=j := by simp [ix];omega
      rcases cause with q|⟨_,q⟩
      · exact ⟨ix i,step i tn,by simp [u,idn,q],rfl,.inl rfl⟩
      exact ⟨i,by omega,by simp [u],by simp [a,idn,q],.inr ⟨rfl,rfl⟩⟩
    exact ⟨ix t,step t tn,by unfold u ix;split <;> split <;> first | rfl | omega,
      rfl,.inl rfl⟩
  obtain ⟨x,_,vx,ex,hx⟩ := rep b (by omega)
  obtain ⟨y,ym,vy,ey,hy⟩ := rep c cn
  have xy : x<y := by unfold ix at hx hy;split at hx <;> split at hy <;> omega
  rw [←ex,←vx,←vy]
  exact g x y xy ym (ex.trans (eq.trans ey.symm))

theorem eliminate (o : Orders E) (free : Free E A k) (w : Walk E A r m v e)
    (g : Rising E m v e) (limit : m+1≤k) : False := by
  induction m using Nat.strongRecOn generalizing v e with
  | ind m ih =>
    have none : ∀ i j, i<j → j≤m → v i=v j ∨ (j<m ∧ e i=e j) → False := by
      intro i j a b c
      obtain ⟨n,u,f,sm,h,l⟩ := shorten o w g a b c
      exact ih n sm h l (by omega)
    exact free limit ⟨w,fun i j a b z => none i j a b (.inl z),
      fun i j a b z => none i j a (by omega) (.inr ⟨b,z⟩)⟩

end Bridge.Clean.Origin
