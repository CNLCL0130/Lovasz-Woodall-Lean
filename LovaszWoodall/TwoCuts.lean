import LovaszWoodall.JoinCycles
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {u : Choice G M} {a b x y z w : V n} {f : Edge n}

theorem blue_step (u : Choice G M) (hx : u.pr.col.blue x) (e : u.cyc.e (x,y))
    (fr : Free M x y) : u.pr.col.blue y := by
  obtain ⟨z,⟨_,hz,T,t⟩,ez⟩ := (u.pr.blueSeg _).mp hx
  have hy := (u.best.1.inc e).2
  apply (u.pr.blueSeg _).mpr
  by_cases yt : T.v y
  · obtain ⟨_,R,_,r,_⟩ := t.splitAtVertex y yt
    exact ⟨z,⟨hy,hz,R,r⟩,ez⟩
  have sep : Apart (point y).v T.v := fun i hi h => yt ((show i=y from hi) ▸ h)
  exact ⟨z,⟨hy,hz,_,(Path.one y).join t
    ⟨⟨G.sym (cy_adj u.best.1 e),fun i mi o => fr i mi (flip.mp o)⟩,
      reverse_cycle u.best.1 e⟩ sep⟩,ez⟩

abbrev SegRel (u : Choice G M) : Rel n := fun i j => Minus G M i j ∧ u.cyc.e (i,j)

theorem blue_path (u : Choice G M) (p : Path (SegRel u) x y P)
    (hx : u.pr.col.blue x) : ∀ i, P.v i → u.pr.col.blue i := by
  induction p with
  | one => exact fun _ e => (show _ = _ from e).symm ▸ hx
  | join p q e _ l r =>
    have hb := blue_step u (l hx _ p.ends.2) e.2 e.1.2
    exact fun i hi => Or.elim hi (l hx i) (r hb i)

noncomputable section
open Classical
def protectedList (u : Choice G M) : Matching n :=
  M ++ (pairs n).filter (fun e => decide (u.pr.col.blue e.1 ∧ u.pr.col.blue e.2))

theorem protect (u : Choice G M) (red : u.pr.col.red a)
    (seg : OnSegment G M u.cyc a b) : OnSegment G (protectedList u) u.cyc a b := by
  obtain ⟨ha,hb,T,t⟩ := seg
  have none : ∀ i, T.v i → ¬ u.pr.col.blue i := by
    intro i hi h
    obtain ⟨R,_,r,_⟩ := t.splitAtVertex i hi
    have rev : Path (SegRel u) i a R := by
      let H : Graph n := ⟨SegRel u,fun h =>
        ⟨⟨G.sym h.1.1,fun e m o => h.1.2 _ m (flip.mp o)⟩,reverse_cycle u.best.1 h.2⟩,
        fun v h => G.ir v h.1.1⟩
      exact reversePath (G := H) r
    exact u.pr.col.apart _ red (blue_path u rev h a r.ends.1)
  refine ⟨ha,hb,T,?_⟩
  have aux : ∀ {i j L}, Path (SegRel u) i j L → (∀ z, L.v z → ¬ u.pr.col.blue z) →
      Path (fun v w => Minus G (protectedList u) v w ∧ u.cyc.e (v,w)) i j L := by
    intro i j L q
    induction q with
    | one => intro; exact .one _
    | @join i j r s A B l k e _ left right =>
      intro no
      refine .join (left (fun _ h => no _ (Or.inl h))) (right (fun _ h => no _ (Or.inr h)))
        ⟨⟨e.1.1,?_⟩,e.2⟩ (by assumption)
      intro f mf o
      rcases List.mem_append.mp mf with h|h
      · exact e.1.2 _ h o
      have blue : u.pr.col.blue f.1 ∧ u.pr.col.blue f.2 :=
        of_decide_eq_true (List.mem_filter.mp h).2
      apply no j (Or.inl l.ends.2)
      rcases o with ⟨eq,_⟩|⟨_,eq⟩
      · exact eq ▸ blue.1
      · exact eq ▸ blue.2
  exact aux t none
end

theorem complement_full (cy : Cycle G.adj C) (hit : C.e f) (mf : f ∈ M)
    (seg : OnSegment G M C a b) (ne : b ≠ a) :
    ∃ R, Path G.adj b a R ∧ (∀ z, R.v z → C.v z) ∧
      (∀ i ∈ M, C.e i → R.e i) ∧ (∀ i, R.e i → C.e i) := by
  obtain ⟨_,_,T,t⟩ := seg
  rcases peel_rel t with ⟨e,_⟩|⟨z,Q,q,edge,na,_⟩
  · exact (ne e.symm).elim
  obtain ⟨P,p,eq⟩ := openEdge cy edge.2
  change Path G.adj a z P at p
  change C = close P a z at eq
  have w : WalkIn M P z b := by
    apply walk_without (y := z) q _ na
    intro i j h
    rw [← eq]
    exact ⟨h.2,h.1.2⟩
  have all : ∀ i ∈ M, C.e i → P.e i := by
    rw [eq]
    exact fun i mi h => Or.resolve_right h (edge.1.2 _ mi)
  obtain ⟨R,r,sub,es,keep,_⟩ := shave (reversePath p) w mf (all _ mf hit)
  exact ⟨R,r,by rw [eq]; exact sub,fun i mi h => keep i mi (all i mi h),by rw [eq]; exact fun i h => Or.inl (es i h)⟩

theorem red_cut (h : 3 ≤ M.length) (red : u.pr.col.red a)
    (seg : OnSegment G M u.cyc a b) (ne : b ≠ a) :
    ∃ R, Path G.adj b a R ∧ (∀ z, R.v z → u.cyc.v z) ∧
      (∀ i, R.e i → u.cyc.e i) ∧
      (∀ i ∈ M, i ≠ u.edge → R.e i) ∧
      (∀ i j, u.pr.col.blue i → SegRel u i j → R.e (i,j)) := by
  classical
  obtain ⟨g,m,hit⟩ := u.some_hit h
  have incl : ∀ e ∈ M, e ∈ protectedList u := fun _ t => List.mem_append.mpr (Or.inl t)
  obtain ⟨R,r,s,all,es⟩ := complement_full u.best.1 hit (incl g m) (protect u red seg) ne
  refine ⟨R,r,s,es,fun i mi ni => all i (incl _ mi) (u.rest _ mi ni),?_⟩
  intro i j bi e
  exact all (i,j) (List.mem_append.mpr (Or.inr (List.mem_filter.mpr
    ⟨all_pairs _ _,decide_eq_true ⟨bi,blue_step u bi e.2 e.1.2⟩⟩))) e.2

theorem split_at_oriented (p : Path G.adj a b P) (e : P.e (x,y)) :
    ∃ i j U W, ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧ Path G.adj i x U ∧
      Path G.adj y j W ∧ Apart U.v W.v ∧ P = glue U W x y := by
  obtain ⟨l,r,U,W,o,t,v,sep,eq⟩ := splitEdge p e
  rcases (show (x=l ∧ y=r) ∨ (x=r ∧ y=l) from o) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,_,Or.inl ⟨rfl,rfl⟩,t,v,sep,eq⟩
  refine ⟨_,_,_,_,Or.inr ⟨rfl,rfl⟩,reversePath v,reversePath t,sep.symm,?_⟩
  rw [eq]; unfold glue; congr 1
  · funext z; exact propext or_comm
  · funext f; rw [flip (e := f) (a := y) (b := x), or_left_comm]
  · exact Nat.add_comm _ _

theorem inside_walk {a : V n} (p : Path G.adj x b W) (d : Apart U.v W.v) (uz : Path G.adj a z U)
    (tp : Path (SegRel u) x y Q) (avoid : ¬ Q.v z) (blue : u.pr.col.blue x)
    (keep : ∀ i j, u.pr.col.blue i → SegRel u i j → (glue U W z x).e (i,j)) :
    WalkIn M W x y := by
  have go : ∀ {i j T}, Path (SegRel u) i j T → ¬ T.v z → u.pr.col.blue i → W.v i →
      W.v j ∧ WalkIn M W i j := by
    intro i j T t
    induction t with
    | one => exact fun _ _ h => ⟨h,fun _ a _ => a⟩
    | @join a b c e R S r s bc _ left right =>
      intro no h i
      obtain ⟨wb,l⟩ := left (fun k => no (Or.inl k)) h i
      have bb := blue_path u r h _ r.ends.2
      have edge : W.e (b,c) := by
        have E := keep b c bb bc
        change U.e (b,c) ∨ W.e (b,c) ∨ (b=z ∧ c=x) ∨ (b=x ∧ c=z) at E
        rcases E with t|t|t|t
        · exact (d b (uz.inc t).1 wb).elim
        · exact t
        · exact (no (Or.inl (t.1 ▸ r.ends.2))).elim
        · exact (no (Or.inr (t.2 ▸ s.ends.1))).elim
      obtain ⟨we,v⟩ := right (fun k => no (Or.inr k)) (blue_step u bb bc.2 bc.1.2) (p.inc edge).2
      exact ⟨we,fun A ha st => v A (st _ _ (l A ha st) edge bc.1.2) st⟩
  exact (go tp avoid blue p.ends.1).2

structure ArcPair (u : Choice G M) (a b x y : V n) where
  L : Trace n
  R : Trace n
  l : Path G.adj a x L
  r : Path G.adj y b R
  dis : Apart L.v R.v
  sub : ∀ i, L.v i ∨ R.v i → u.cyc.v i
  edges : ∀ e, L.e e ∨ R.e e → u.cyc.e e
  keep : ∀ i ∈ M, i ≠ u.edge → L.e i ∨ R.e i

theorem cut_twice (k : 3 ≤ M.length) (red : u.pr.col.red a) (red' : u.pr.col.red b)
    (blue : u.pr.col.blue x) (seg : OnSegment G M u.cyc a b) (ne : b ≠ a)
    (seg' : OnSegment G M u.cyc x y) (ne' : y ≠ x) :
    Nonempty (ArcPair u a b x y) ∨ Nonempty (ArcPair u b a x y) := by
  obtain ⟨R,r,sub,es,all,keep⟩ := red_cut k red seg ne
  obtain ⟨_,_,D,d⟩ := seg'
  rcases peel_rel d with ⟨e,_⟩|⟨z,Q,q,xz,nx,_⟩
  · exact (ne' e.symm).elim
  obtain ⟨i,j,U,W,ord,p,t,dis,eq⟩ := split_at_oriented r (keep _ _ blue xz)
  subst R
  have rj : u.pr.col.red j := ord.elim (fun l => l.2.symm ▸ red) (fun l => l.2.symm ▸ red')
  have bz := blue_step u blue xz.2 xz.1.2
  have hit : ∃ g ∈ M, W.e g := by
    apply Classical.byContradiction
    intro no
    have zt : Path (SegRel u) z j W :=
      along t (fun i h => es i (Or.inr (Or.inl h))) (fun i mi e => no ⟨i,mi,e⟩)
    exact u.pr.col.apart _ rj (blue_path u zt bz _ t.ends.2)
  obtain ⟨g,m,hg⟩ := hit
  have walk := inside_walk t dis p q nx bz keep
  obtain ⟨T,s,st,et,kt,_⟩ := shave t walk m hg
  have arcs : Nonempty (ArcPair u i j x y) := by
    refine ⟨⟨U,T,p,s,fun v h l => dis v h (st _ l),
      fun v hv => sub v (Or.imp_right (st _) hv),?_,?_⟩⟩
    · intro e he
      exact es e (Or.imp_right (fun l => Or.inl (et e l)) he)
    · intro e me neq
      rcases (show U.e e ∨ W.e e ∨ Same e x z from all e me neq) with l|l|l
      · exact Or.inl l
      · exact Or.inr (kt e me l)
      exact (xz.1.2 _ me l).elim
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr arcs
  exact Or.inl arcs
end LW
