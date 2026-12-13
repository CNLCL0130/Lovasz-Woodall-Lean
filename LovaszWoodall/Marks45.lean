import LovaszWoodall.Rows
namespace LW.Block
open HopOne Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n}
  {a b x y : V n} {D : Region n} {S : Scene n}

theorem start_restrict {R : Rel n} (p : Path R a b P) (vx : P.v x) :
    ∃ T, Path R a x T := by
  have aux : ∀ {a b x} {P : Trace n}, Path R a b P → P.v x →
      ∃ T, Path R a x T ∧ ∀ i, T.v i → P.v i := by
    intro a b x P p m
    induction p with
    | one =>
      have eq : x=_ := m
      subst x; exact ⟨_,.one _,fun _ h => h⟩
    | join p q e d l r =>
      rcases (show _ ∨ _ from m) with h|h
      · obtain ⟨_,u,s⟩ := l h
        exact ⟨_,u,fun _ m => .inl (s _ m)⟩
      obtain ⟨_,u,s⟩ := r h
      exact ⟨_,p.join u e (fun i m h => d i m (s _ h)),fun i m => Or.imp_right (s i) m⟩
  obtain ⟨_,t,_⟩ := aux p vx
  exact ⟨_,t⟩

theorem Row.seg (r : Row G M C) (cy : Cycle G.adj C)
    (i : r.P.v x) (j : r.P.v y) : OnSegment G M C x y := by
  have p := along (M:=M) r.p (fun _ e => (r.street _ e).1)
    (fun f m h => (r.street _ h).2 f m (.inl ⟨rfl,rfl⟩))
  exact segment_chain (x:=r.a) cy
    ⟨r.inside _ r.p.ends.1,r.inside _ i,start_restrict p i⟩
    ⟨r.inside _ r.p.ends.1,r.inside _ j,start_restrict p j⟩

theorem clip (p : Path G.adj a b P) (m : P.v x) (dx : D x) :
    ∃ i T, Path G.adj i b T ∧ D i ∧ T.v i ∧
      (∀ e, T.e e → P.e e) ∧ (∀ z, T.v z → P.v z) ∧
      (∀ z, P.v z → D z → T.v z) := by
  induction fuel : P.size using Nat.strongRecOn generalizing P a with
  | ind k ih =>
  by_cases da : D a
  · exact ⟨_,_,p,da,p.ends.1,fun _ t => t,fun _ t => t,fun _ t _ => t⟩
  rcases peel p with ⟨_,rfl⟩|⟨c,T,t,_,_,rfl⟩
  · exact (da ((show x=a from m) ▸ dx)).elim
  have inc : ∀ z, (glue (point a) T a c).v z → D z → T.v z :=
    fun z h d => Or.resolve_left h (fun e => da ((show z=a from e) ▸ d))
  obtain ⟨i,W,w,d,v,l,s,u⟩ := ih T.size (by simp [glue,point] at fuel; omega) t (inc _ m dx) rfl
  exact ⟨_,_,w,d,v,fun e h => .inr (.inl (l _ h)),fun z h => .inr (s z h),
    fun z h dz => u _ (inc z h dz) dz⟩

theorem internal (p : Path G.adj a b P) (hx : P.v x) (xa : x ≠ a) (xb : x ≠ b) :
    ∃ i j, i ≠ j ∧ P.e (x,i) ∧ P.e (x,j) := by
  obtain ⟨j,U,W,u,w,_,sep,rfl⟩ := Fan.split_vertex p hx xb
  rcases peel (reversePath u) with ⟨e,_⟩|⟨i,T,t,_,_,rfl⟩
  · exact (xa e).elim
  exact ⟨i,j,fun e => sep _ (.inr t.ends.1) (e.symm ▸ w.ends.1),
    .inl (.inr (.inr (.inl ⟨rfl,rfl⟩))),.inr (.inr (.inl ⟨rfl,rfl⟩))⟩

def Double (S : Scene n) (a : V n) (r : Row S.G S.M S.C) :=
  ∃ x y, x ≠ y ∧ r.P.v x ∧ r.P.v y ∧ S.rim a x ∧ S.rim a y

def Big (S : Scene n) (r : Row S.G S.M S.C) := ∃ a, S.D a ∧ Double S a r

theorem two_rims (r : Row S.G S.M S.C) (m : r.P.v x) (dx : S.rim a x) :
    ∃ i j, r.P.v i ∧ r.P.v j ∧ S.rim a i ∧ S.rim a j ∧
      ∀ z, r.P.v z → S.rim a z → z=i ∨ z=j := by
  obtain ⟨i,T,t,hi,vi,e,u,s⟩ := clip r.p m dx
  obtain ⟨j,Q,q,hj,vj,l,w,d⟩ := clip (reversePath t) vi hi
  refine ⟨_,_,u _ vi,u _ (w _ vj),hi,hj,?_⟩
  intro z vz hz
  by_cases zi : z=i
  · exact .inl zi
  right
  apply Classical.byContradiction
  intro zj
  obtain ⟨b,c,ne,h,k⟩ := internal q (d _ (s _ vz hz) hz) zj zi
  have st : ∀ f, Q.e f → Street S.M S.C f := fun f g => r.street _ (e _ (l _ g))
  exact hz.2 ⟨b,c,ne,⟨_,_,_,hj.1,hi.1,q,st,h⟩,⟨_,_,_,hj.1,hi.1,q,st,k⟩⟩

theorem Double.unique {r : Row S.G S.M S.C} (d : Double S a r)
    (da : S.D a) (db : S.D b) (v : r.P.v x) (m : S.rim b x) : b=a := by
  obtain ⟨i,j,ne,l,u,t,w⟩ := d
  apply Classical.byContradiction
  intro h
  have sep := Scene.separate da db (Ne.symm h)
  exact ne ((sep _ _ t.1 m.1 (r.seg S.o.1 l v)).trans (sep _ _ w.1 m.1 (r.seg S.o.1 u v)).symm)

theorem Double.twin {r : Row S.G S.M S.C} (d : Double S a r)
    (v : r.P.v x) : Twin S.G S.M S.C (enum (S.rim a)) x := by
  obtain ⟨i,j,ne,l,u,t,w⟩ := d
  exact ⟨i,mem.mpr t,j,mem.mpr w,ne,r.seg S.o.1 v l,r.seg S.o.1 v u⟩

theorem single_rim {r : Row S.G S.M S.C} (d : ¬ Big S r)
    (da : S.D a) (db : S.D b) (v : r.P.v x) (m : S.rim a x)
    (w : r.P.v y) (l : S.rim b y) : x=y := by
  by_cases e : a=b
  · subst b
    exact Classical.byContradiction (fun ne => d ⟨_,da,_,_,ne,v,w,m,l⟩)
  exact Scene.separate da db e _ _ m.1 l.1 (r.seg S.o.1 v w)
end LW.Block
