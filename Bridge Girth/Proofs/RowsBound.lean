import TripleRows
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V} {k : Nat}

theorem noTri (sys : System E (inc s)) (free : Free E All k) (hk : 3 ≤ k) {a b c : P} {x y z : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (l : E a x y) (m : E b y z) (e : E c x z) : False := by
  have diff : ∀ {p x y}, E p x y → x ≠ y := by
    rintro _ _ _ e rfl; exact sys.irr e
  let v := fun i : Nat => if i=0 then x else if i=1 then y else z
  let f := fun i : Nat => if i=0 then a else b
  refine free (r := c) (m := 2) (v := v) (e := f) (by omega)
    ⟨⟨by decide,e,?_,fun _ _ => trivial,?_⟩,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact l
    exact m
  · intro i _; unfold f; split <;> assumption
  · intro i j lt le
    unfold v
    repeat' first | omega | exact diff l | exact diff e | exact diff m | split
  intro i j lt le
  rw [show i=0 by omega,show j=1 by omega]; exact ab

theorem rowBound (D : Data E s ps vs) (free : Free E All k) (hk : 3 ≤ k) :
    s.length ≤ 3*rs vs.length + 2*ps.length := by
  let l := s.map Prod.swap
  have nd : l.Nodup := mapDistinct D.nd (fun _ _ _ _ e => by
    simpa using congrArg Prod.swap e)
  have fit : ∀ z ∈ l, inc s z.2 z.1 := by
    intro z m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact mu
  obtain ⟨t,b,asc,le⟩ := rowPack D.sys fit nd (fun z m => D.row (_,_) (fit z m))
  have slots := b.board
  have uniq : ∀ {i j : Packet V P} {x y : V}, E i.x x y → E j.x x y → i.x=j.x :=
    fun x y => owner D (o := false) rfl free (by omega) x y
  have ok : Induced vs t Packet.a Packet.b Packet.c := by
    refine ⟨⟨D.vertices,b.nd,?_,?_,?_,?_⟩,?_⟩
    · intro i m
      obtain ⟨a,y,c,_⟩ := b.ok i m
      exact ⟨D.col (_,_) (fit _ a),D.col (_,_) (fit _ y),D.col (_,_) (fit _ c)⟩
    · intro i m j n e q
      apply slots.left.inj _ m _ n e
      exact uniq (i := i) (j := j) (asc _ m).1 (e.symm ▸ q.symm ▸ (asc _ n).1)
    · intro i m j n e q
      apply slots.left.inj _ m _ n e
      exact uniq (i := i) (j := j) (asc _ m).2.2 (e.symm ▸ q.symm ▸ (asc _ n).2.2)
    · intro i m j n e q
      apply slots.right.inj _ m _ n e
      exact uniq (i := i) (j := j) (asc _ m).2.1 (e.symm ▸ q.symm ▸ (asc _ n).2.1)
    rintro _ _ _ ⟨⟨i,mi,rfl,rfl⟩,⟨j,mj,rfl,e⟩,⟨u,mu,g,h⟩⟩
    by_cases ij : i.x=j.x
    · have := slots.top.inj _ mi _ mj e.symm ij
      subst j; exact ⟨i,mi,rfl,rfl,rfl⟩
    by_cases iu : i.x=u.x
    · have := slots.left.inj _ mi _ mu g.symm iu
      subst u; exact ⟨i,mi,rfl,h,rfl⟩
    by_cases ju : j.x=u.x
    · have := slots.right.inj _ mj _ mu h.symm ju
      subst u; exact ⟨j,mj,g,rfl,e⟩
    exact False.elim (noTri D.sys free hk (Ne.symm ju) (Ne.symm iu) (Ne.symm ij)
      (show E u.x i.a j.b from g ▸ h ▸ (asc _ mu).1)
      (show E j.x j.b i.c from e ▸ (asc _ mj).2.1) (asc _ mi).2.2)
  have h := ok.bound
  have : l.length=s.length := List.length_map _
  omega
end Bridge.Clean.Fan
