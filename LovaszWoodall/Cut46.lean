import LovaszWoodall.StructureClosed
namespace LW.Block
open HopOne Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b x y z w : V n} {f g : Edge n}

theorem cross_free (u : Path G.adj a w U) (t : Path G.adj x b W)
    (off : Apart U.v W.v) (h : WalkIn M (glue U W w x) a y) (my : W.v y) :
    WalkIn M U a w ∧ Free M w x := by
  have aux : ∀ A : Region n, A a →
      (∀ i j, A i → U.e (i,j) → Free M i j → A j) → A w ∧ Free M w x := by
    intro A aa step
    have r := h (fun i => (U.v i ∧ A i) ∨ (A w ∧ Free M w x)) (.inl ⟨u.ends.1,aa⟩) (by
      rintro i j (⟨vi,ai⟩|e) ed fr
      · rcases (show U.e (i,j) ∨ W.e (i,j) ∨ (i=w ∧ j=x) ∨ (i=x ∧ j=w) from ed)
          with l|l|⟨rfl,rfl⟩|⟨rfl,_⟩
        · exact .inl ⟨(u.inc l).2,step _ _ ai l fr⟩
        · exact (off i vi (t.inc l).1).elim
        · exact .inr ⟨ai,fr⟩
        exact (off _ vi t.ends.1).elim
      exact .inr e)
    exact r.resolve_left (fun k => off _ k.1 my)
  exact ⟨fun A aa step => (aux A aa step).1,(aux U.v u.ends.1 (fun _ _ _ e _ => (u.inc e).2)).2⟩

theorem cut_head (p : Path G.adj a b P) (h : WalkIn M P a x) (ne : x ≠ a)
    (mf : f ∈ M) (hit : P.e f) :
    ∃ w U W, Path G.adj a w U ∧ Path G.adj x b W ∧ Apart U.v W.v ∧
      P = glue U W w x ∧ WalkIn M U a w ∧ Free M w x ∧
      (∀ i ∈ M, P.e i → W.e i) ∧ (∀ y, WalkIn M P b y → WalkIn M W b y) := by
  have m := h P.v p.ends.1 (fun _ _ _ e _ => (p.inc e).2)
  obtain ⟨w,W,U,t,u,_,d,rfl⟩ := Fan.split_vertex (reversePath p) m ne
  have eq : glue W U x w = glue U W w x := by
    unfold glue
    congr 1
    · funext i; exact propext or_comm
    · funext i; exact propext (by rw [show Same i x w ↔ Same i w x from flip]; exact (or_congr Iff.rfl or_comm).trans (by simp only [or_assoc, or_comm, or_left_comm]))
    exact Nat.add_comm _ _
  rw [eq] at h hit ⊢
  have off : Apart U.v W.v := fun i m k => d i k m
  have l := reversePath u
  have r := reversePath t
  obtain ⟨walk,fr⟩ := cross_free l r off h t.ends.2
  have keep : ∀ i ∈ M, (glue U W w x).e i → W.e i := by
    intro i mi e
    exact (Or.resolve_left e (fun k => barrier l mi k walk)).resolve_right (fr i mi)
  refine ⟨_,_,_,l,r,off,rfl,walk,fr,keep,?_⟩
  intro y hy
  intro A init step
  have z := hy (fun i => W.v i ∧ A i ∧ WalkIn M W b i)
    ⟨t.ends.1,init,fun _ m _ => m⟩ (by
    rintro i j ⟨vi,ai,wi⟩ e f'
    rcases (show U.e (i,j) ∨ W.e (i,j) ∨ (i=w ∧ j=x) ∨ (i=x ∧ j=w) from e)
      with l'|l'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (d _ vi (l.inc l').1).elim
    · exact ⟨(t.inc l').2,step _ _ ai l' f',fun B m s => s _ _ (wi B m s) l' f'⟩
    · exact (d _ vi l.ends.2).elim
    exact (barrier t mf (keep _ mf hit) wi).elim)
  exact z.2.1

structure Gap (G : Graph n) (M : Matching n) (C : Trace n) (a x : V n) where
  w : V n
  U : Trace n
  p : Path G.adj a w U
  walk : WalkIn M U a w
  sub : ∀ i, U.v i → C.v i
  edge : ∀ i, U.e i → C.e i
  link : C.e (w,x)
  free : Free M w x
  out : ¬ U.v x

theorem Gap.seg (d : Gap G M C a x) (cy : Cycle G.adj C) {i} (m : d.U.v i) :
    OnSegment G M C x i := by
  have s : ∀ j, d.U.e j → Street M C j := by
    intro j e
    refine ⟨d.edge _ e,?_⟩
    intro f mf same
    apply barrier d.p mf _ d.walk
    rcases same with ⟨l,r⟩|⟨l,r⟩
    · rw [Prod.ext l r]; exact e
    rw [show f=(j.2,j.1) from Prod.ext l r]
    obtain ⟨i,k,_,_,o,_,_,_,eq⟩ := splitEdge d.p e
    rw [eq]; exact .inr (.inr (o.elim (fun m => .inr ⟨m.2,m.1⟩) (fun m => .inl ⟨m.2,m.1⟩)))
  let r : Row G M C := ⟨a,d.w,d.U,d.p,d.sub,s⟩
  have l : OnSegment G M C d.w x := by
    have e := cy.inc d.link
    have h : Apart (point d.w).v (point x).v := fun z u v =>
      d.out (Eq.mp (congrArg d.U.v (show d.w = x from Eq.trans (Eq.symm u) v)) d.p.ends.2)
    exact ⟨e.1,e.2,_,(Path.one _).join (.one _) ⟨⟨cy_adj cy d.link,d.free⟩,d.link⟩ h⟩
  exact segment_chain cy l (r.seg cy d.p.ends.2 m)

namespace Scene
variable {S : Scene n}
structure Strip (S : Scene n) (g : Edge n) (x y : V n) where
  mg : g ∈ S.M
  seen : S.C.e g
  l : Gap S.G S.M S.C g.1 x
  r : Gap S.G S.M S.C g.2 y
  P : Trace n
  p : Path S.G.adj x y P
  sub : ∀ i, P.v i → S.C.v i
  edge : ∀ i, P.e i → S.C.e i
  kept : ∀ i ∈ S.M, i ≠ g → i ≠ S.f → P.e i
  left : Apart l.U.v P.v
  right : Apart r.U.v P.v
  dis : Apart l.U.v r.U.v
  all : ∀ i, S.C.v i → l.U.v i ∨ r.U.v i ∨ P.v i
  size : S.C.size = l.U.size + r.U.size + P.size

theorem strip (mg : g ∈ S.M) (hit : S.C.e g)
    (sx : OnSegment S.G S.M S.C g.1 x) (sy : OnSegment S.G S.M S.C g.2 y)
    (nx : x ≠ g.1) (ny : y ≠ g.2) : Nonempty (Strip S g x y) := by
  obtain ⟨P,p,eq⟩ := openEdge S.o.1 hit
  have many : ∃ f ∈ S.M, P.e f := by
    apply Classical.byContradiction
    intro no
    have le : score S.C S.M ≤ 1 := by
      apply only_one (f:=g) (matching_nd S.h.mat)
      intro i m e
      rw [eq] at e
      exact same_mat S.h.mat mg m (Or.resolve_left e (fun v => no ⟨i,m,v⟩))
    have := S.k; have := S.one; omega
  obtain ⟨f,mf,hf⟩ := many
  obtain ⟨w,U,W,u,t,d,rfl,h,fr,k,reach⟩ := cut_head p (segWalk sx eq mg) nx mf hf
  obtain ⟨z,V,T,v,s,e,rfl,h',fr',k',_⟩ :=
    cut_head (reversePath t) (reach y (segWalk sy eq mg)) ny mf (k _ mf hf)
  have ed : ∀ i, (glue U (glue V T z y) w x).e i → S.C.e i := by
    rw [eq]; exact fun _ m => .inl m
  have vs : ∀ i, (glue U (glue V T z y) w x).v i → S.C.v i := by
    rw [eq]; exact fun _ m => m
  let l : Gap S.G S.M S.C g.1 x :=
    ⟨_,_,u,h,fun _ m => vs _ (.inl m),fun _ m => ed _ (.inl m),
     ed _ (.inr (.inr (.inl ⟨rfl,rfl⟩))),fr,fun m => d _ m t.ends.1⟩
  let r : Gap S.G S.M S.C g.2 y :=
    ⟨_,_,v,h',fun _ m => vs _ (.inr (.inl m)),fun _ m => ed _ (.inr (.inl (.inl m))),
     ed _ (.inr (.inl (.inr (.inr (.inl ⟨rfl,rfl⟩))))),fr',fun m => e _ m s.ends.1⟩
  refine ⟨⟨mg,hit,l,r,_,reversePath s,fun _ m => vs _ (.inr (.inr m)),
    fun _ m => ed _ (.inr (.inl (.inr (.inl m)))),?_,fun _ m j => d _ m (.inr j),e,
    fun _ m j => d _ m (.inl j),?_,?_⟩⟩
  · intro i mi ni nf
    apply k' _ mi
    apply k _ mi
    have a : S.C.e i := Classical.byContradiction (fun n => nf (S.o.2.2.2 i mi n))
    rw [eq] at a
    exact Or.resolve_right a (fun o => ni (same_mat S.h.mat mg mi o))
  · intro i m; rw [eq] at m; exact m
  exact (congrArg Trace.size eq).trans (Nat.add_assoc _ _ _).symm
end Scene
end LW.Block
