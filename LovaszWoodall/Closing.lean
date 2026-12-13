import LovaszWoodall.TwoCuts
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {P Q R : Trace n}
  {u : Choice G M} {a b x y z : V n}

theorem extend_to (p : Path G.adj a x P) (q : Path G.adj x b Q)
    (ne : x ≠ b) (avoid : ∀ i, P.v i → Q.v i → i=x ∨ i=b) :
    ∃ t T, Path G.adj a t T ∧ G.adj t b ∧ P.size ≤ T.size ∧
      (∀ i, T.v i → P.v i ∨ (Q.v i ∧ i ≠ b ∧ i ≠ x)) ∧
      (∀ e, P.e e → T.e e) ∧ (∀ i j, (close T t b).e (i,j) →
        P.e (i,j) ∨ Q.v i) := by
  rcases peel q with ⟨h,_⟩|⟨v,V,r,xv,nx,rfl⟩
  · exact (ne h).elim
  rcases peel (reversePath r) with ⟨e,_⟩|⟨w,W,s,bw,nb,eq⟩
  · subst v
    refine ⟨_,_,p,xv,Nat.le_refl _,fun _ h => Or.inl h,fun _ h => h,?_⟩
    intro i j h
    rcases (show P.e (i,j) ∨ (i=x ∧ j=b) ∨ (i=b ∧ j=x) from h) with l|l|l
    · exact Or.inl l
    · exact Or.inr (Or.inl l.1)
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.2))
  have sub : ∀ i, W.v i → V.v i := by rw [eq]; exact fun i h => Or.inr h
  have sep : Apart P.v W.v := by
    intro i h k
    rcases avoid i h (Or.inr (sub i k)) with e|e
    · exact nx (e ▸ sub i k)
    exact nb (e ▸ k)
  refine ⟨_,_,p.join (reversePath s) xv sep,G.sym bw,Nat.le_add_right _ _,?_,
    fun _ h => Or.inl h,?_⟩
  · intro i h
    exact Or.imp_right (fun l => ⟨Or.inr (sub i l),fun e => nb (e ▸ l),
      fun e => nx (e ▸ sub i l)⟩) h
  · intro i j h
    change (P.e (i,j) ∨ W.e (i,j) ∨ (i=x ∧ j=v) ∨ (i=v ∧ j=x)) ∨
      (i=w ∧ j=b) ∨ (i=b ∧ j=w) at h
    rcases h with (l|l|l|l)|l|l
    · exact Or.inl l
    · exact Or.inr (Or.inr (sub i (s.inc l).1))
    · exact Or.inr (Or.inl l.1)
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.1))
    · exact Or.inr (Or.inr (l.1.symm ▸ sub w s.ends.1))
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.2))

def Clean (u : Choice G M) (a x : V n) (P : Trace n) :=
  Path G.adj x a P ∧ x ≠ a ∧ ¬ P.v u.edge.1 ∧ ¬ P.v u.edge.2 ∧
  ¬u.cyc.e (a,x) ∧ ∀ i, P.v i → u.cyc.v i → i=x ∨ i=a

def insertEdge (u : Choice G M) (R : Trace n) (b y : V n) :=
  close (glue R (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2) b u.edge.1)
    y u.edge.2

theorem insert_ok (h : Hyp G M) (r : Path G.adj y b R)
    (oa : ¬R.v u.edge.1) (ob : ¬R.v u.edge.2)
    (l : G.adj u.edge.1 b) (s : G.adj u.edge.2 y) :
    Cycle G.adj (insertEdge u R b y) ∧ (insertEdge u R b y).e u.edge := by
  have e := h.mat.1 _ u.inside
  have sep : Apart (point u.edge.1).v (point u.edge.2).v := by
    intro i p q
    have eq : u.edge.1 = u.edge.2 := Eq.trans (Eq.symm p) q
    exact G.ir _ (eq ▸ e : G.adj u.edge.2 u.edge.2)
  have d : Apart R.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v := by
    intro i hi h
    rcases (show i=u.edge.1 ∨ i=u.edge.2 from h) with rfl|rfl <;> contradiction
  refine ⟨⟨_,_,_,r.join ((Path.one _).join (.one _) e sep) (G.sym l) d,s,?_,rfl⟩,
    Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))⟩
  have := r.size_pos
  simp only [glue,point]; omega

theorem direct_close (h : Hyp G M) (c : Clean u a x P)
    (A : ArcPair u b a x y) (l : G.adj u.edge.1 b) (s : G.adj u.edge.2 y) :
    Goal G M := by
  obtain ⟨t,T,p,e,_,sub,keep,_⟩ := extend_to A.l c.1 c.2.1
    (fun i hi hv => c.2.2.2.2.2 i hv (A.sub i (Or.inl hi)))
  have sep : Apart T.v A.R.v := by
    intro i hi hr
    rcases sub i hi with hl|⟨hp,n,m⟩
    · exact A.dis _ hl hr
    exact (c.2.2.2.2.2 i hp (A.sub i (Or.inr hr))).elim m n
  have r := A.r.join (reversePath p) (G.sym e) sep.symm
  have out : ∀ i, (glue A.R T a t).v i → u.cyc.v i ∨ P.v i := by
    intro i hi
    rcases (show A.R.v i ∨ T.v i from hi) with z|z
    · exact Or.inl (A.sub _ (Or.inr z))
    exact (sub _ z).imp (fun l => A.sub _ (Or.inl l)) And.left
  obtain ⟨cy,hit⟩ := insert_ok h r
    (fun z => (out _ z).elim u.off.1 c.2.2.1) (fun z => (out _ z).elim u.off.2 c.2.2.2.1) l s
  refine ⟨_,cy,?_⟩
  intro i mi
  by_cases he : i = u.edge
  · exact he.symm ▸ hit
  exact Or.inl (Or.inl ((A.keep _ mi he).elim (fun z => Or.inr (Or.inl (keep _ z))) Or.inl))

structure SplitResult (u : Choice G M) (a b x y : V n) where
  arcs : ArcPair u a b x y
  C : Trace n
  D : Trace n
  cy : Cycle G.adj C
  dy : Cycle G.adj D
  dis : Apart C.v D.v
  cov : Covers M C D
  left : ∀ i, arcs.L.e i → C.e i
  right : ∀ i, arcs.R.e i → D.e i
  oldL : ∀ i j, C.e (i,j) → u.cyc.v i → i ≠ a → i ≠ x → u.cyc.e (i,j)
  oldR : ∀ i j, D.e (i,j) → u.cyc.v i → u.cyc.e (i,j) ∨
      (i=b ∧ j=u.edge.1) ∨ (i=y ∧ j=u.edge.2)

theorem split_close (h : Hyp G M) (c : Clean u a x P)
    (A : ArcPair u a b x y) (l : G.adj u.edge.1 b) (s : G.adj u.edge.2 y) :
    Nonempty (SplitResult u a b x y) := by
  obtain ⟨t,T,p,e,len,sub,keep,old⟩ := extend_to A.l c.1 c.2.1
    (fun i hi hv => c.2.2.2.2.2 i hv (A.sub i (Or.inl hi)))
  have long : 3 ≤ A.L.size := by
    rcases peel A.l with ⟨eq,_⟩|⟨z,Z,q,_,_,eq⟩
    · exact (c.2.1 eq.symm).elim
    have nz : z ≠ x := by
      intro h
      apply c.2.2.2.2.1
      apply A.edges _ (Or.inl _)
      rw [eq,h]
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have := q.size_two nz
    rw [eq]; simp only [glue,point]; omega
  have cy : Cycle G.adj (close T t a) :=
    ⟨_,_,_,reversePath p,G.sym e,Nat.le_trans long len,rfl⟩
  obtain ⟨dy,hit⟩ := insert_ok h A.r
    (fun z => u.off.1 (A.sub _ (Or.inr z))) (fun z => u.off.2 (A.sub _ (Or.inr z))) l s
  refine ⟨⟨A,_,_,cy,dy,?_,?_,fun i hi => Or.inl (keep _ hi),
    fun i hi => Or.inl (Or.inl hi),?_,?_⟩⟩
  · intro i hi hv
    change A.R.v i ∨ i=u.edge.1 ∨ i=u.edge.2 at hv
    rcases sub i hi with hl|⟨hp,n,m⟩
    · rcases hv with r|r|r
      · exact A.dis i hl r
      · exact u.off.1 (r ▸ A.sub i (Or.inl hl))
      · exact u.off.2 (r ▸ A.sub i (Or.inl hl))
    · rcases hv with r|r|r
      · exact (c.2.2.2.2.2 _ hp (A.sub _ (Or.inr r))).elim m n
      · exact c.2.2.1 (r ▸ hp)
      · exact c.2.2.2.1 (r ▸ hp)
  · intro i mi
    by_cases eq : i = u.edge
    · subst i; exact Or.inr hit
    exact (A.keep _ mi eq).imp (fun z => Or.inl (keep _ z)) (fun z => Or.inl (Or.inl z))
  · intro i j he vi ni mi
    exact A.edges _ (Or.inl ((old i j he).resolve_right
      (fun z => (c.2.2.2.2.2 i z vi).elim mi ni)))
  · intro i j he vi
    change (A.R.e (i,j) ∨ (False ∨ False ∨ (i=u.edge.1 ∧ j=u.edge.2) ∨
      (i=u.edge.2 ∧ j=u.edge.1)) ∨ (i=b ∧ j=u.edge.1) ∨ (i=u.edge.1 ∧ j=b)) ∨
      (i=y ∧ j=u.edge.2) ∨ (i=u.edge.2 ∧ j=y) at he
    have n1 : i ≠ u.edge.1 := fun t => u.off.1 (t ▸ vi)
    have n2 : i ≠ u.edge.2 := fun t => u.off.2 (t ▸ vi)
    rcases he with (z|(z|z|z|z)|z|z)|z|z
    · exact Or.inl (A.edges _ (Or.inr z))
    · contradiction
    · contradiction
    · exact (n1 z.1).elim
    · exact (n2 z.1).elim
    · exact Or.inr (Or.inl z)
    · exact (n1 z.1).elim
    · exact Or.inr (Or.inr z)
    · exact (n2 z.1).elim
end LW
