import LovaszWoodall.Orientation
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {a b c d x y : V n}
  {P Q C : Trace n} {f : Edge n}

theorem peel_rel {R : Rel n} (h : Path R a b P) :
    (a = b ∧ P = point a) ∨
    ∃ z T, Path R z b T ∧ R a z ∧ ¬ T.v a ∧ P = glue (point a) T a z := by
  induction h with
  | one => exact Or.inl ⟨rfl,rfl⟩
  | @join a b c d P Q p q e dis i _ =>
    right
    rcases i with ⟨rfl,rfl⟩|⟨z,T,t,az,na,rfl⟩
    · exact ⟨_,_,q,e,dis _ rfl,rfl⟩
    · have sep : Apart T.v Q.v := fun x u => dis x (Or.inr u)
      exact ⟨_,_,t.join q e sep,az,fun h => Or.elim h na (dis _ (Or.inl rfl)),
        glue_assoc _ _ _ _ _ _ _⟩

theorem walk_without {R : Rel n} (p : Path R a b Q)
    (sub : ∀ i j, R i j → (close P x y).e (i,j) ∧ Free M i j)
    (no : ¬ Q.v x) : WalkIn M P a b := by
  intro S ha step
  induction p with
  | one => exact ha
  | @join i j k l U W p q e _ left right =>
    apply right (fun h => no (Or.inr h))
    have u := left (fun h => no (Or.inl h)) ha
    obtain ⟨h,fr⟩ := sub _ _ e
    apply step j k u _ fr
    refine Or.resolve_right h ?_
    intro o
    rcases (show (j=x ∧ k=y) ∨ (j=y ∧ k=x) from o) with h|h
    · exact no (Or.inl (h.1 ▸ p.ends.2))
    exact no (Or.inr (h.2 ▸ q.ends.1))

theorem complement_segment (cy : Cycle G.adj C) (hit : C.e f) (mf : f ∈ M)
    (seg : OnSegment G M C a b) (ne : b ≠ a) :
    ∃ R, Path G.adj b a R ∧ (∀ z, R.v z → C.v z) ∧
      (∀ i ∈ M, C.e i → R.e i) := by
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
  obtain ⟨R,r,sub,_,keep,_⟩ := shave (reversePath p) w mf (all _ mf hit)
  exact ⟨R,r,by rw [eq]; exact sub,fun i mi h => keep i mi (all i mi h)⟩

variable {u : Choice G M}
theorem Choice.some_hit (u : Choice G M) (k : 3 ≤ M.length) :
    ∃ f ∈ M, u.cyc.e f := by
  apply Classical.byContradiction
  intro h
  have l := u.single
  have z : ∀ L : Matching n, (∀ i ∈ L, ¬u.cyc.e i) → score u.cyc L = 0 := by
    intro L
    induction L with
    | nil => intro; rfl
    | cons e L ih =>
      intro he
      rw [score,if_neg (he _ (by simp)),ih (fun i hi => he i (List.mem_cons_of_mem _ hi))]
  have := z M (fun i mi e => h ⟨i,mi,e⟩)
  omega

theorem Choice.rest (u : Choice G M) (i : Edge n) (mi : i ∈ M)
    (ne : i ≠ u.edge) : u.cyc.e i := by
  obtain ⟨_,_,_,uniq⟩ := missing u.single
  exact Classical.byContradiction fun no =>
    ne ((uniq _ mi no).trans (uniq _ u.inside u.missed).symm)

theorem complement_choice (u : Choice G M) (k : 3 ≤ M.length)
    (seg : OnSegment G M u.cyc a b) (ne : b ≠ a) :
    ∃ R, Path G.adj b a R ∧ (∀ z, R.v z → u.cyc.v z) ∧
      (∀ i ∈ M, i ≠ u.edge → R.e i) := by
  obtain ⟨_,mf,hf⟩ := u.some_hit k
  obtain ⟨R,r,s,t⟩ := complement_segment u.best.1 hf mf seg ne
  exact ⟨R,r,s,fun i mi ni => t _ mi (u.rest _ mi ni)⟩

/-- Joining an outside path to a segment of the opposite color closes
    a covering cycle. The only vertex of P on the cycle is a. -/
theorem no_opposite (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (order : Same u.edge x y) (p : Path G.adj a x P)
    (inter : ∀ z, P.v z → u.cyc.v z → z = a) (ny : ¬ P.v y)
    (two : TwoAttachments G M u.cyc a y) : False := by
  obtain ⟨b,ne,seg,by'⟩ := other_attachment two
  obtain ⟨T,t,sub,keep⟩ := complement_choice u k seg ne
  have edge := h.mat.1 u.edge u.inside
  have ends : G.adj x y ∧ ¬u.cyc.v x ∧ ¬u.cyc.v y := by
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · subst x; subst y; exact ⟨edge,u.off⟩
    · subst x; subst y; exact ⟨G.sym edge,u.off.2,u.off.1⟩
  rcases peel p with ⟨rfl,_⟩|⟨c,Q,q,ac,na,rfl⟩
  · exact ends.2.1 seg.1
  have sep : Apart T.v Q.v := by
    intro z zt zq
    have eq := inter z (Or.inr zq) (sub _ zt)
    exact na (eq ▸ zq)
  have sep' : Apart (glue T Q a c).v (point y).v := by
    intro z hz e
    change z=y at e
    subst z
    exact Or.elim hz (fun l => ends.2.2 (sub _ l)) (fun l => ny (Or.inr l))
  have r := (t.join q ac sep).join (.one y) ends.1 sep'
  apply mx.1
  refine ⟨_,⟨_,_,_,r,by',?_,rfl⟩,?_⟩
  · have := t.size_two ne
    simp only [glue,point]; omega
  intro i mi
  by_cases ni : i = u.edge
  · subst i; exact Or.inl (Or.inr (Or.inr order))
  exact Or.inl (Or.inl (Or.inl (keep i mi ni)))

def without (G : Graph n) (M : Matching n) : Graph n where
  adj := Minus G M
  sym := fun e => ⟨G.sym e.1,fun i mi he => e.2 i mi (flip.mp he)⟩
  ir := fun x e => G.ir x e.1

theorem bridge_avoid (p : Path (Minus G M) a x P)
    (order : Same u.edge x y) (inter : ∀ z, P.v z → u.cyc.v z → z = a) :
    ¬P.v y := by
  intro hy
  have no : ¬u.cyc.v y ∧ ¬u.cyc.v x := by
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · subst x; subst y; exact u.off.symm
    · subst x; subst y; exact u.off
  obtain ⟨U,W,t,w,_,sub,sep⟩ := fork (G := without G M) p hy
  have out : Apart W.v u.cyc.v := by
    intro z hz hc
    have eq := inter z (sub _ hz) hc
    subst z
    have e := sep a t.ends.1 hz
    exact no.1 (e ▸ hc)
  have r : Path (Minus G [u.edge]) x y W := by
    apply w.mono
    intro i j e
    exact ⟨e.1,fun f mf => by simp at mf; subst f; exact e.2 _ u.inside⟩
  rcases order with ⟨l,k⟩|⟨l,k⟩
  · subst x; subst y; exact u.pr.bridge W r out
  · subst x; subst y
    exact u.pr.bridge W (reversePath (G := without G [u.edge]) r) out

theorem clean_end (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (p : Path (Minus G M) a b P)
    (inter : ∀ z, P.v z → u.cyc.v z → z = a ∨ z = b)
    (order : Same u.edge x y) (two : TwoAttachments G M u.cyc a y) :
    ¬ P.v x := by
  intro hx
  obtain ⟨U,W,t,w,sub,_,sep⟩ := fork (G := without G M) p hx
  have inner : ∀ z, U.v z → u.cyc.v z → z=a := by
    intro z hz hc
    rcases inter z (sub _ hz) hc with he|he
    · exact he
    subst z
    have e := sep b hz w.ends.1
    subst b
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · exact (u.off.1 (l.symm ▸ hc)).elim
    · exact (u.off.2 (r.symm ▸ hc)).elim
  exact no_opposite h k mx order (t.mono (fun _ _ e => e.1))
    inner (bridge_avoid t order inner) two

theorem bypass_contra (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (s : Shortest u) (p : Path (Minus G M) a b P)
    (red : u.pr.col.red a) (blue : u.pr.col.blue b)
    (inter : ∀ z, P.v z → u.cyc.v z → z = a ∨ z = b)
    (off : ¬ P.v u.edge.1 ∧ ¬ P.v u.edge.2)
    (mf : f ∈ M) (seen : u.cyc.e f) (o : Same f a b) : False := by
  obtain ⟨_,_,_,_,D,_,_,_,_,_,_,cy,gd,miss,one,_,vert,_⟩ :=
    switch_any h k s mf seen o red blue
  have same : score D M = score u.cyc M := Nat.add_right_cancel (one.trans u.single.symm)
  have best : Best G M D :=
    ⟨cy,gd,by rw [same]; exact u.best.2.2.1,by rw [same]; exact u.best.2.2.2⟩
  obtain ⟨_,_,_,uniq⟩ := missing one
  obtain ⟨pr⟩ := bp h k mx best mf miss
    (fun i mi ni => (uniq i mi ni).trans (uniq _ mf miss).symm)
  have q : Path (Minus G [f]) a b P := by
    apply p.mono
    intro i j e
    exact ⟨e.1,fun l ml => by simp at ml; subst l; exact e.2 _ mf⟩
  have out : Apart P.v D.v := by
    intro z hz dz
    rcases (vert z).mp dz with ⟨c,i,j⟩|e|e
    · exact (inter _ hz c).elim i j
    · exact off.1 (e ▸ hz)
    · exact off.2 (e ▸ hz)
  rcases o with ⟨l,r⟩|⟨l,r⟩
  · subst a; subst b; exact pr.bridge P q out
  · subst a; subst b; exact pr.bridge P (reversePath (G := without G [f]) q) out

theorem clean_link (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (s : Shortest u) (p : Path (Minus G M) a b P)
    (red : u.pr.col.red a) (blue : u.pr.col.blue b)
    (inter : ∀ z, P.v z → u.cyc.v z → z = a ∨ z = b) :
    (¬ P.v u.edge.1 ∧ ¬ P.v u.edge.2) ∧ ¬ u.cyc.e (a,b) := by
  have off : ¬ P.v u.edge.1 ∧ ¬ P.v u.edge.2 :=
    ⟨clean_end h k mx (reversePath (G := without G M) p) (fun z a b => (inter z a b).symm)
      (Or.inl ⟨rfl,rfl⟩) (u.pr.blueTwo _ blue),
    clean_end h k mx p inter (Or.inr ⟨rfl,rfl⟩) (u.pr.redTwo _ red)⟩
  refine ⟨off,?_⟩
  intro hit
  have ab := cy_adj u.best.1 hit
  have free : Free M a b := by
    intro e me o
    have seen : u.cyc.e e := by
      rcases o with ⟨l,r⟩|⟨l,r⟩
      · exact (show (a,b) = e from Prod.ext l.symm r.symm) ▸ hit
      · exact Eq.mp (congrArg u.cyc.e (show (b,a) = e from Prod.ext l.symm r.symm))
          (reverse_cycle u.best.1 hit)
    exact bypass_contra h k mx bp s p red blue inter off me seen o
  obtain ⟨z,seg,ez⟩ := (u.pr.blueSeg _).mp blue
  obtain ⟨hb,hz,Q,q⟩ := seg
  have ha := (u.best.1.inc hit).1
  by_cases aq : Q.v a
  · obtain ⟨_,T,_,t,_⟩ := q.splitAtVertex a aq
    exact u.pr.col.apart _ red ((u.pr.blueSeg _).mpr ⟨z,⟨ha,hz,T,t⟩,ez⟩)
  have sep : Apart (point a).v Q.v := fun i hi hq => aq ((show i=a from hi) ▸ hq)
  exact u.pr.col.apart _ red ((u.pr.blueSeg _).mpr
    ⟨z,⟨ha,hz,_,(Path.one a).join q ⟨⟨ab,free⟩,hit⟩ sep⟩,ez⟩)

end LW
