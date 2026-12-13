import LovaszWoodall.Face44
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}
open Pool

structure Arc (F : Context n) (C : Trace n) (U W : Region n) where
  x : V n
  y : V n
  e : Edge n
  P : Trace n
  fx : U x
  fy : W y
  ne : x ≠ y
  me : e ∈ F.M
  ce : C.e e
  p : Path F.G.adj y x P
  sub : ∀ i, P.v i → C.v i
  skip : ¬ P.v e.1 ∧ ¬ P.v e.2
  keep : ∀ i ∈ F.M, i ≠ e → C.e i → P.e i

theorem make_arc (t : F.Top C) (q : 2 ≤ F.q) (m : f ∈ F.M) (e : C.e f)
    (a : F.pick C U f.1) (b : F.pick C W f.2) : Nonempty (F.Arc C U W) := by
  obtain ⟨x,mx,sx,nx⟩ := a
  obtain ⟨y,my,sy,ny⟩ := b
  obtain ⟨P,p,eq⟩ := openEdge t.cy e
  have many : ∃ g ∈ F.M, P.e g := by
    apply byContradiction
    intro no
    have le : score C F.M ≤ 1 := by
      apply only_one (f:=f) (matching_nd F.h.mat)
      intro i mi k
      rw [eq] at k
      exact same_mat F.h.mat m mi (Or.resolve_left k (fun v => no ⟨i,mi,v⟩))
    rw [t.score_eq] at le; omega
  obtain ⟨g,mg,hg⟩ := many
  obtain ⟨w,L,R,l,r,d,rfl,_,_,k,reach⟩ := cut_head p (segWalk sx eq m) nx mg hg
  obtain ⟨z,V,T,v,s,o,rfl,_,_,k',_⟩ :=
    cut_head (reversePath r) (reach y (segWalk sy eq m)) ny mg (k _ mg hg)
  have ne : x ≠ y := by
    intro h; subst y
    rcases peel s with ⟨_,rfl⟩|⟨_,_,u,_,n,_⟩
    · exact False.elim (k' _ mg (k _ mg hg))
    exact n u.ends.2
  refine ⟨⟨x,y,f,T,mx,my,ne,m,e,s,?_,⟨fun h => d _ l.ends.1 (.inr h),fun h => o _ v.ends.1 h⟩,?_⟩⟩
  · intro i u; rw [eq]; exact .inr (.inr u)
  intro i mi ni h
  apply k' _ mi
  apply k _ mi
  rw [eq] at h
  exact Or.resolve_right h (fun w => ni (same_mat F.h.mat m mi w))

theorem Picture.arc (p : F.Picture C U W) : Nonempty (F.Arc C U W) := by
  have q : 2 ≤ F.q := by have := p.common_count; omega
  obtain ⟨_,m,e,l|l⟩ := p.opposite
  · exact make_arc p.t q m e l.1 l.2
  obtain ⟨w⟩ := make_arc p.t q m e l.1 l.2
  exact ⟨⟨_,_,_,_,w.fy,w.fx,Ne.symm w.ne,w.me,w.ce,reversePath w.p,w.sub,w.skip,w.keep⟩⟩

theorem Duel.layout (d : F.Duel C A) : Nonempty (Layout44 F.G F.M C) := by
  obtain ⟨w⟩ := d.picture.arc
  obtain ⟨b,a,mb,ma,e,no⟩ := d.crossing
  obtain ⟨t,l⟩ := (Net.node (H:=F.net C)).mpr (d.left _ mb)
  obtain ⟨s,r⟩ := (Net.node (H:=F.net C)).mpr ma.1
  have ms := d.mateB ma r
  have mt := d.mateA mb l
  obtain ⟨f,mf,fa⟩ := Net.dsym (H:=F.net C) r
  obtain ⟨g,mg,gb⟩ := (show (F.net C).D b t from l)
  have ne : g ≠ f := by
    intro k; subst g
    apply no
    refine ⟨f,mf,?_⟩
    rcases fa with ⟨u,v⟩|⟨u,v⟩ <;> rcases gb with ⟨i,j⟩|⟨i,j⟩
    · exact .inl ⟨i,v⟩
    · exact (F.G.ir _ ((j.symm.trans v) ▸ e)).elim
    · exact (F.G.ir _ ((i.symm.trans u) ▸ e)).elim
    exact .inr ⟨u,j⟩
  refine ⟨⟨F.Z,s,t,a,b,w.x,w.y,d.forward.side ms,d.backward.side mt,?_,?_,?_,
    mem.mpr w.fx,mem.mpr w.fy,w.ne,f,g,w.e,(d.top.miss.mp mf).1,(d.top.miss.mp mg).1,
    w.me,ne,fa,gb,F.G.sym e,⟨⟨_,mf,.inl rfl⟩,⟨_,mf,.inr rfl⟩⟩,
    ⟨⟨_,mg,.inl rfl⟩,⟨_,mg,.inr rfl⟩⟩,d.top.off,w.ce,w.P,w.p,w.sub,w.skip,w.keep⟩⟩
  · exact fun _ k h => d.across d.separation (mem.mp k) (mem.mp h)
  · exact fun _ k h => d.across (Arena.sep_sym d.separation) (mem.mp k) (mem.mp h)
  exact fun _ k h => d.disjoint _ (mem.mp k) (mem.mp h)
end LW.Multi.Context
