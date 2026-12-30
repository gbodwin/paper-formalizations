import OriginLedger
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

structure Result (E : Edge P V) (s : Rows P V) (ps : List P) (vs xs : List V)
    (n p T h D : Nat) : Prop where
  data : Data E s ps vs
  kept : s.length ≤ T ∧ T ≤ 131072*s.length
  rows : Uniform s Prod.fst ps p T h
  columns : Uniform s Prod.snd vs n T D
  nd : xs.Nodup
  sub : xs ⊆ vs
  first : First E s xs
  sources : p*vs.length ≤ 1099511627776*(xs.length*s.length) ∧
    xs.length*s.length ≤ 1048576*(p*vs.length)

/-- No splitting. All comparisons and both budgets refer to the parameters
prior to the supplied cleaning. -/
theorem core (d : Data E s ps vs) (pt : 0<T) (nt : n≤T) (pp : p≤T)
    (hi : s.length≤T) (lo : T≤16*s.length)
    (r : Regular s Prod.fst ps p T) (c : Regular s Prod.snd vs n T) :
    ∃ t l w y h D, List.Sublist t s ∧
      Result (restrict E (inc t)) t l w y n p T h D := by
  let h := 4*width T p
  let D := 2*width T n
  obtain ⟨ph,rl,ru,b⟩ := scales r pp
  obtain ⟨_,cl,cu,_⟩ := scales c nt
  have pl : T ≤ p*h := by unfold h; rw [Nat.mul_left_comm];omega
  have pu : p*h ≤ 8*T := by unfold h; rw [Nat.mul_left_comm];omega
  have nl : T ≤ n*D := by unfold D; rw [Nat.mul_left_comm];omega
  have nu : n*D ≤ 4*T := by unfold D; rw [Nat.mul_left_comm];omega
  have vh := Nat.le_trans (Nat.mul_le_mul_right D c.size.2) nu
  have qh := Nat.le_trans (Nat.mul_le_mul_right h r.size.2) pu
  have rc : ∀ z∈s, 2*mass s Prod.fst z.1 ≤ h :=
    fun z i => by have := (b _ (d.row z i)).2;unfold h;omega
  obtain ⟨t,xs,ts,xv,first,paid⟩ := extract d (by unfold h;omega : 0<h)
    (fun z i => by have := (b _ (d.row z i)).1;unfold h;omega) rc lo vh
  have cap : ∀ z∈s, mass s Prod.fst z.1 ≤ h := fun z i => by have := rc z i;omega
  obtain ⟨u,l,w,y,ut,lp,wv,yx,loss,f,yw,row,col,rmin,cmin⟩ :=
    prune t ps vs xs (h/1048576) (D/1048576) h first xv.subset (xv.nodup d.vertices)
      (fun z i => d.row z (ts.subset i)) (fun z i => d.col z (ts.subset i))
      (fun z i => Nat.le_trans (mono ts) (cap z (ts.subset i)))
  have large := budget qh vh paid loss
  have us := ut.trans ts
  have dat : Data (restrict E (inc u)) u l w := by
    refine ⟨?_,us.nodup d.nd,lp.nodup d.labels,wv.nodup d.vertices,row,col⟩
    have sys := d.sys.restrictTo (inc u)
    have ie : (fun q x => inc s q x ∧ inc u q x) = inc u := by
      funext q x;exact propext ⟨fun i => i.2,fun i => ⟨us.subset i,i⟩⟩
    rw [ie] at sys;exact sys
  have ur := uniform dat.labels row (Nat.le_trans lp.length_le r.size.2) pt pl pu large
    rmin (fun z i => Nat.le_trans (mono us) (cap z (us.subset i)))
  have uc := uniform dat.vertices col (Nat.le_trans wv.length_le c.size.2) pt nl
    (show n*D ≤ 8*T by omega) large cmin
    (fun z i => Nat.le_trans (mono us) ((scales c nt).2.2.2 _ (col z i |> wv.subset)).2)
  have ny := (yx.trans xv).nodup d.vertices
  have ff : First (restrict E (inc u)) u y := by
    intro z m
    obtain ⟨x,i,j,⟨e,g⟩,a⟩ := f z m
    refine ⟨x,i,j,⟨e,g.imp_right (fun b => ⟨b,i,?_⟩)⟩,a⟩
    rw [e]; exact m
  exact ⟨u,l,w,y,h,D,us,dat,⟨Nat.le_trans us.length_le hi,large⟩,ur,uc,ny,yw,ff,
    (sourceSize dat.nd f ny yw pt ur uc).2.2⟩

def SourceWitness (o : Bool) (n p k T : Nat) : Prop :=
  ∃ (Q W : Type) (F : Edge Q W) (B : Q → Q → Prop), ∃ u l w y h D,
    Mode o B ∧ Free F B k ∧ Result F u l w y n p T h D

theorem upgrade {o : Bool} (pt : 0<T) (nt : n≤T) (pp : p≤T)
    (clean : CleanWitness o n p k T) : SourceWitness o n p k T := by
  obtain ⟨_,_,_,_,_,_,_,mode,d,free,hi,lo,r,c⟩ := clean
  obtain ⟨t,l,w,y,h,D,_,a⟩ := core d pt nt pp hi lo r c
  exact ⟨_,_,_,_,t,l,w,y,h,D,mode,free.restrictTo (inc t),a⟩

end Bridge.Clean.Origin
