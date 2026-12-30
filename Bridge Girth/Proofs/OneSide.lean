import Jumps
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s t : Rows P V}
    {ps : List P} {vs : List V}

abbrev Decor (P V : Type) := Rows P (V × Nat)
def derived (E : Edge P V) (u : Decor P V) : Edge P (V × Nat) :=
  fun p x y => inc u p x ∧ inc u p y ∧ E p x.1 y.1

/-- A single output works for every cutoff and every label order simultaneously.
Each surviving path keeps its old label. Only vertices can have several copies. -/
def Extraction (E : Edge P V) (s : Rows P V) (p n B : Nat) : Prop :=
  ∃ (u : Decor P V) (l : List P) (r : List (V × Nat)) (scale q : Nat),
    Data (derived E u) u l r ∧ s.length ≤ B*u.length ∧ u.length ≤ s.length ∧
    q ≤ p ∧ scale ≤ s.length ∧ scale ≤ 4*u.length ∧ l.length ≤ p ∧ Regular u Prod.fst l q (4*scale) ∧
    Regular u Prod.snd r n (4*scale) ∧
    (∀ z ∈ u, (z.1,z.2.1) ∈ s) ∧
    (∀ a ∈ u, ∀ b ∈ u, a.1 = b.1 → a.2.1 = b.2.1 → a = b) ∧
    (∀ (A : P → P → Prop) (k : Nat), Free E A k → Free (derived E u) A k)

theorem Data.extract (d : Data E s ps vs) {l : List P} {B : Nat}
    (ts : t.Sublist s) (ls : l.Sublist ps)
    (labels : ∀ x ∈ t, x.1 ∈ l) (positive : 0 < t.length) (cost : s.length ≤ B*t.length)
    (bounded : ∀ q ∈ l, l.length * mass t Prod.fst q ≤ 4*t.length) :
    Extraction E s ps.length vs.length (B*4) := by
  let T := 4*t.length
  have nd := ts.nodup d.nd
  have nl := ls.nodup d.labels
  have vertices : ∀ x ∈ t, x.2 ∈ vs := fun x hx => d.col x (ts.subset hx)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil t (List.length_pos_iff.mp positive)
  have pl := List.length_pos_of_mem (labels x hx)
  have pv := List.length_pos_of_mem (vertices x hx)
  obtain ⟨rank,inj⟩ := ranking l
  have side := colSide rank inj labels
  let g := tag t Prod.snd (across rank) (width T vs.length)
  have wc : 0 < width T vs.length := Nat.zero_lt_succ _
  obtain ⟨r,v,nr,br,vt,hv,gv⟩ := side.sample d.vertices vertices wc
    (Nat.le_trans (by unfold T; omega : t.length ≤ T) (room pv)) (List.Sublist.refl _)
  obtain ⟨w,L,R,wv,lt,rt,loss,fl,gr,la,ra⟩ :=
    peel Prod.fst g (floorMass T l.length) (floorMass T vs.length) v l r
      (fun z hz => labels z (vt.subset hz)) gv
  have wt := wv.trans vt
  have budget : t.length ≤ 4*w.length := by
    have pay1 := payment (Nat.le_refl l.length) T
    have pay2 := payment br T
    unfold T at *
    omega
  have left : Eligible w Prod.fst L l.length T := by
    refine ⟨lt.nodup nl,lt.length_le,fl,fun q hq => ⟨la q hq,?_⟩⟩
    have h := bounded q (lt.subset hq)
    rw [Nat.mul_comm] at h
    exact Nat.le_trans (mono wt) (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le pl).mpr h))
  have right : Eligible w g R vs.length T :=
    ⟨rt.nodup nr,Nat.le_trans rt.length_le br,gr,fun q hq =>
      ⟨ra q hq,Nat.le_trans (mono wt) (side.cap nd wc q)⟩⟩
  let f := fun z : P × V => (z.1,g z)
  let u := w.map f
  have size : u.length = w.length := List.length_map _
  have ul : Eligible u Prod.fst L l.length T := Eligible.map left
  have ur : Eligible u Prod.snd R vs.length T := Eligible.map right
  have frac : T ≤ 16*u.length := by unfold T; omega
  have ht : 0 < T := by unfold T; omega
  have original : ∀ z ∈ u, (z.1,z.2.1) ∈ s := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ts.subset (wt.subset ha)
  have inject : ∀ a ∈ u, ∀ b ∈ u, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
    intro a ha b hb eq1 eq2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact congrArg f (Prod.ext eq1 eq2)
  have sys : System (derived E u) (inc u) := by
    refine ⟨fun a => d.sys.irr a.2.2,fun a b => ⟨a.1,b.2.1,d.sys.trans a.2.2 b.2.2⟩,
      fun a => ⟨a.1,a.2.1⟩,?_⟩
    intro q x y a b ne
    have neq : x.1 ≠ y.1 := fun eq => ne (Prod.mk.inj (inject (q,x) a (q,y) b rfl eq)).2
    exact (d.sys.total (p := q) (original (q,x) a) (original (q,y) b) neq).imp
      (fun xy => ⟨a,b,xy⟩) (fun yx => ⟨b,a,yx⟩)
  have distinct : u.Nodup := by
    apply mapDistinct (wt.nodup nd)
    intro a _ b _ eq
    obtain ⟨ef,eg⟩ := Prod.mk.inj eq
    exact Prod.ext ef (congrArg Prod.fst eg)
  refine ⟨u,L,R,t.length,l.length,⟨sys,distinct,ul.nd,ur.nd,ul.cover,ur.cover⟩,?_,?_,
    ls.length_le,ts.length_le,(by omega),Nat.le_trans lt.length_le ls.length_le, ul.regular ht frac,ur.regular ht frac,original,inject,?_⟩
  · rw [size,Nat.mul_assoc]
    exact Nat.le_trans cost (Nat.mul_le_mul_left B budget)
  · rw [size]; exact (wt.trans ts).length_le
  · exact fun _ _ free => nodesOnly d.sys.orders free Prod.fst (fun _ _ _ e => e.2.2)
end Bridge.Clean
