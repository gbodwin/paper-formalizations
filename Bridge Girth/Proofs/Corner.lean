import Links
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {X P V : Type} {s : Rows P V} {E : Edge P V} {t : List X}
  {f g h : X → P} {w : X → V} {a b c r j : P} {u z v x y : V}

def corner (E : Edge P V) (t : List X) (w : X → V) (f g h : X → P) (c a r b : P) :=
  ∃ u z x y, point t w f g a b u ∧ point t w f g r b z ∧
    point t w f h r c x ∧ point t w g h b c y ∧
    E b u z ∧ E r z x ∧ E c x y ∧ E b y u

theorem orient (D : Board s t w f g h) (d : Plane E s) (ne : a ≠ r)
    (l : turn E t w f g h c a b) (m : turn E t w f g h c r b) :
    corner E t w f g h c a r b ∨ corner E t w f g h c r a b := by
  obtain ⟨x,y,u,A,by',au,xy,ax,yu⟩ := l
  obtain ⟨x',y',z,rx,by'',rz,xy',zx,yz⟩ := m
  have eq := d.meet (by'.ne D.gh) (by'.use D.right) (by'.flip.use D.top)
    (by''.use D.right) (by''.flip.use D.top)
  subst y'
  have diff := au.flip.other rz.flip D.right ne
  rcases d.sys.total (au.flip.use D.right) (rz.flip.use D.right) diff with e|e
  · exact .inl ⟨u,z,x',y,au,rz,rx,by',e,zx,xy',yu⟩
  exact .inr ⟨z,u,x,y,rz,au,‹point t w f h a c x›,by',e,ax,xy,yz⟩

theorem forbidden (D : Board s t w f g h) (d : Plane E s) (ne : a ≠ r) (bj : b ≠ j)
    (l : point t w f g a b u) (m : point t w f g r b z)
    (rx : point t w f h r c x) (bc : b ≠ c)
    (uz : E b u z) (zx : E r z x)
    (n : point t w f g a j v) (rj : r ≠ j) (jy : point t w g h j c y)
    (xy : E c x y) (yv : E j y v) (ac : a ≠ c) (uv : E a u v) : False :=
  d.five (l.ne D.fg) ne ac (n.ne D.fg) (m.ne D.fg).symm bc bj
    (rx.ne D.fh) rj (jy.ne D.gh).symm uv uz zx xy yv

theorem oneCorner (D : Board s t w f g h) (d : Plane E s) (ne : a ≠ r) (ac : a ≠ c)
    (l : corner E t w f g h c a r b) (m : corner E t w f g h c a r j) : b=j := by
  by_cases bj : b=j
  · exact bj
  obtain ⟨u,z,x,y,au,rz,rx,by',uz,zx,xy,yu⟩ := l
  obtain ⟨v,z',x',y',av,rz',rx',jy,vz,zx',xy',yv⟩ := m
  have eq := d.meet (rx.ne D.fh) (rx.use D.left) (rx.flip.use D.top)
    (rx'.use D.left) (rx'.flip.use D.top)
  subst x'
  exfalso
  rcases d.sys.total (au.use D.left) (av.use D.left) (au.other av D.left bj) with uv|vu
  · exact forbidden D d ne bj au rz rx (by'.ne D.gh) uz zx av (rz'.ne D.fg) jy xy' yv ac uv
  exact forbidden D d ne (Ne.symm bj) av rz' rx (jy.ne D.gh) vz zx' au (rz.ne D.fg) by' xy yu ac vu

theorem turn.left (l : turn E t w f g h c a b) (D : Board s t w f g h) : a ≠ c := by
  obtain ⟨_,_,_,e,_⟩ := l; exact e.ne D.fh

end Bridge.Clean.Fan
