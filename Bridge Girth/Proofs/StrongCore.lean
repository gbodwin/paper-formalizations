import StrongSplit
set_option autoImplicit false
namespace Bridge.Clean.Strong
open Hop Hop.Core Distance Distance.Online
variable {n p T k m h i : Nat} {V P R : Type} {c : Scale R}
  {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V}

/-- Only the ordered infinite parameter is changed. -/
def Admits (n p T : Nat) :=
  ∃ (P V : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V)
    (ps : List P) (vs : List V), Data E s ps vs ∧ Strict A ∧ Full s ps ∧
      (∀ r, SplitFreeAt E A r) ∧ vs.length=n ∧ ps.length=p ∧ s.length=T

def Opt (n p T : Nat) :=
  Admits n p T ∧ ∀ j, Admits n p j → j ≤ T

theorem oldBound (a : Admits n p T) (i : Nat) : Feasible true n p i T := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,_,q,z,w,g⟩ := a
  exact ⟨P,V,E,A,s,ps,vs,o,d,sepFree ((splitIff d.sys.orders o).mp q),w,z,g⟩

theorem bound (hn : 0<n) (rp : GameValue n p k) (a : Admits n p T) :
    T ≤ k+p := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,_,q,rfl,rfl,rfl⟩ := a
  obtain ⟨N⟩ := Link.naming hn
  have u := (splitIff d.sys.orders o).mp q
  have g := (exactGame List.nodup_range (rangeLive hn)).mp rp.1
    (image d N) o (transport d N u) rfl
  simpa using g

theorem optimal (hn : 0<n) (rp : GameValue n p k) : Opt n p (k+p) := by
  obtain ⟨P,E,A,s,ps,d,o,f,z,w,g,_⟩ := fullRows hn rp
  exact ⟨⟨P,Nat,E,A,s,ps,_,d,o,f,(splitIff d.sys.orders o).mpr z,
    List.length_range,w,g⟩,fun _ a => bound hn rp a⟩

theorem existsOpt (hn : 0<n) (p : Nat) : ∃ T, Opt n p T := by
  obtain ⟨_,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  exact ⟨_,optimal hn rp⟩

theorem identity (hn : 0<n) (rp : GameValue n p k) (opt : Opt n p T) :
    T=k+p := Nat.le_antisymm (bound hn rp opt.1) (opt.2 _ (optimal hn rp).1)

theorem lemma45Force (hn : 0<n) (opt : Opt n p T) :
    Force (List.range n) (T-p) p [] [] := by
  obtain ⟨_,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f⟩ := fullRows hn rp
  rw [identity hn rp opt,Nat.add_sub_cancel]
  exact f

theorem lemma46 (hn : 0<n) (opt : Opt n p T) :
    AnySmall (List.range n) (T-p) p [] [] ∧ Win (List.range n) (T-p) p [] [] := by
  obtain ⟨k,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  rw [identity hn rp opt,Nat.add_sub_cancel]
  have b : Bound (List.range n) p k := (exactGame List.nodup_range (rangeLive hn)).mp rp.1
  exact ⟨allSmall (blank List.nodup_range) (by rw [Nat.zero_add]; exact b),rp.1⟩

theorem lemma45 (hn : 2≤n) (fit : p≤n*n) (rp : GameValue n p k) (a : Admits n p T) :
    T≤5*k := by
  have := bound (by omega) rp a
  have := Online.pairs rp.1 hn fit
  omega

theorem theorem44 (hn : 2≤n) (fit : p≤n*n) (rp : GameValue n p k) (opt : Opt n p T) :
    k ≤ T ∧ T ≤ 5*k :=
  ⟨by have := identity (by omega) rp opt; omega,lemma45 hn fit rp opt.1⟩

theorem acyclicTest (a : AcyclicSize n p T) : Admits n p T := by
  obtain ⟨P,V,E,A,s,ps,vs,d,o,f,⟨rank,up⟩,free,rfl,rfl,rfl⟩ := a
  exact ⟨P,V,E,A,s,ps,vs,d,o,f,(splitIff d.sys.orders o).mpr
    (aligned d.sys.orders o (uncap d free) rank up),rfl,rfl,rfl⟩

theorem keep (d : Data E s ps vs) (o : Strict A) (b : ∀ r, SplitFreeAt E A r) :
    ∃ K : P → V → Prop, DAG (restrict E K) ∧ (∀ r, SplitFreeAt (restrict E K) A r) ∧
      s.length ≤ (retained s K).length + (vs.length-1) := by
  obtain ⟨K,g,f,w⟩ := dagKeep d o ((splitIff d.sys.orders o).mp b)
  exact ⟨K,g,(splitIff (d.filtered K).sys.orders o).mpr f,w⟩

theorem corollary47 (hn : 0<n) (hp : 0<p) (a : Admits n p T) :
    ∃ j, AcyclicSize n p j ∧ Admits n p j ∧ T≤2*j := by
  obtain ⟨_,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  obtain ⟨j,g,b⟩ := fromGame (C:=1) hn hp rp (by simpa using bound hn rp a)
  exact ⟨j,g,acyclicTest g,b⟩

theorem lemma35 (u : DenseScale c) (hn : 2≤n) (fit : p≤n*n)
    (dp : DP c (attained c) n p m) (a : Admits n p T) : T ≤ 5*m := by
  obtain ⟨_,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  exact Nat.le_trans (lemma45 hn fit rp a)
    (Nat.mul_le_mul_left 5 (onlineToDP u (by omega) fit rp dp))

theorem theorem32 (u : DenseScale c) (hn : 2≤n) (fit : p≤n*n)
    (dp : DP c (attained c) n p m) (a : Admits n p T) (v : Maximum false n p 2 i) :
    T ≤ 5*m ∧ m ≤ i :=
  ⟨lemma35 u hn fit dp a,theorem32Upper dp v (by omega)⟩

theorem theorem49 (u : DenseScale c) (tr : Translations c) (hn : 2≤n) (fit : p≤n*n)
    (b : Definition20 c n p h) (a : Admits n p T) : T ≤ 15*(p*h) := by
  obtain ⟨_,dp⟩ := finiteDP c (attained c) n p
  exact reduce49 u tr b hn dp (lemma35 u hn fit dp a)
end Bridge.Clean.Strong
