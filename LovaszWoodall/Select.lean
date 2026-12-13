import LovaszWoodall.Boundary
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {P Q : Trace n}
  {f g : Edge n} {u : Choice G M} {a b x y : V n}

def Forward (u : Choice G M) (a b : V n) (P : Trace n) (f : Edge n) :=
  MixedAt u f ∧ ∃ U W, Path G.adj a f.1 U ∧ Path G.adj f.2 b W ∧
    Apart U.v W.v ∧ P = glue U W f.1 f.2

theorem Forward.hit (r : Forward u a b P f) : P.e f := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := r
  exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))

theorem Forward.append (r : Forward u a b P f) (q : Path G.adj x y Q)
    (e : G.adj b x) (d : Apart P.v Q.v) : Forward u a y (glue P Q b x) f := by
  obtain ⟨m,U,W,p,w,s,rfl⟩ := r
  exact ⟨m,U,_,p,w.join q e (fun z h => d z (Or.inr h)),
    fun z h k => Or.elim k (s z h) (d z (Or.inl h)),glue_assoc _ _ _ _ _ _ _⟩

theorem Forward.prepend (r : Forward u x y Q f) (p : Path G.adj a b P)
    (e : G.adj b x) (d : Apart P.v Q.v) : Forward u a y (glue P Q b x) f := by
  obtain ⟨m,U,W,t,w,s,rfl⟩ := r
  exact ⟨m,_,W,p.join t e (fun z h k => d z h (Or.inl k)),w,
    fun z h k => Or.elim h (fun l => d z l (Or.inr k)) (fun l => s z l k),
    (glue_assoc _ _ _ _ _ _ _).symm⟩

theorem glue_rev (P Q : Trace n) (a b : V n) : glue P Q a b = glue Q P b a := by
  unfold glue; congr 1
  · funext z; exact propext or_comm
  · funext f; rw [flip (e := f) (a := a) (b := b),or_left_comm]
  · exact Nat.add_comm _ _

theorem find_forward (normal : Normal u) (p : Path G.adj a b P)
    (sub : ∀ z, P.v z → u.cyc.v z) (edges : ∀ e, P.e e → u.cyc.e e)
    (red : u.pr.col.red a) (blue : u.pr.col.blue b) : ∃ f, Forward u a b P f := by
  induction p with
  | one => exact (u.pr.col.apart _ red blue).elim
  | @join a b c d A B l r bc dis i j =>
    by_cases bl : u.pr.col.blue b
    · obtain ⟨f,h⟩ := i (fun z h => sub _ (Or.inl h)) (fun z h => edges _ (Or.inl h)) red bl
      exact ⟨_,h.append r bc dis⟩
    by_cases rc : u.pr.col.red c
    · obtain ⟨f,h⟩ := j (fun z h => sub _ (Or.inr h))
        (fun z h => edges _ (Or.inr (Or.inl h))) rc blue
      exact ⟨_,h.prepend l bc dis⟩
    have rb := ((u.pr.col.part _).mp (sub _ (Or.inl l.ends.2))).resolve_right bl
    have cb := ((u.pr.col.part _).mp (sub _ (Or.inr r.ends.1))).resolve_left rc
    have e : u.cyc.e (b,c) := edges _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have m : (b,c) ∈ M := by
      apply Classical.byContradiction
      intro no
      apply bl
      apply blue_step u cb (reverse_cycle u.best.1 e)
      intro g mg h
      rcases h with ⟨z,t⟩|⟨z,t⟩
      · exact normal g mg (Eq.mp (congrArg u.cyc.e (Prod.ext z t).symm) (reverse_cycle u.best.1 e))
          ⟨z.symm ▸ cb,t.symm ▸ rb⟩
      exact no (Eq.mp (congrArg (fun o => o ∈ M) (Prod.ext z t)) mg)
    exact ⟨(b,c),⟨m,e,rb,cb⟩,_,_,l,r,dis,rfl⟩

theorem backward_of_second (h : Hyp G M) (normal : Normal u) (t : Forward u a b P f)
    (sub : ∀ z, P.v z → u.cyc.v z) (edges : ∀ e, P.e e → u.cyc.e e)
    (mg : MixedAt u g) (pg : P.e g) (ne : g ≠ f) : ∃ e, Forward u b a P e := by
  obtain ⟨mf,U,W,p,q,d,rfl⟩ := t
  have tail : ∀ {i j L}, Path G.adj i j L → (∀ z, L.v z → (glue U W f.1 f.2).v z) →
      (∀ e, L.e e → (glue U W f.1 f.2).e e) →
      u.pr.col.red j → u.pr.col.blue i → ∃ e, Forward u j i L e :=
    fun r s t h k => find_forward normal (reversePath r)
      (fun z hz => sub z (s _ hz)) (fun e he => edges _ (t _ he)) h k
  have adj := h.mat.1 f mf.1
  rw [glue_rev]
  rcases (show U.e g ∨ W.e g ∨ Same g f.1 f.2 from pg) with hit|hit|o
  · obtain ⟨i,j,A,B,ord,l,r,s,eq⟩ := splitEdge p hit
    have lft : ∃ e, Forward u f.1 a U e := by
      rcases ord with ⟨l1,l2⟩|⟨l1,l2⟩
      · have bj : u.pr.col.blue j := l2 ▸ mg.2.2.2
        subst U
        obtain ⟨e,w⟩ := tail r (fun z k => Or.inl (Or.inr k))
          (fun z k => Or.inl (Or.inr (Or.inl k))) mf.2.2.1 bj
        rw [glue_rev]
        have ij : u.cyc.e (i,j) := edges _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
        exact ⟨_,w.append (reversePath l) (G.sym (cy_adj u.best.1 ij)) s.symm⟩
      · subst i; subst j; subst U
        rw [glue_rev]
        exact ⟨_,mg,_,_,reversePath r,reversePath l,s.symm,rfl⟩
    obtain ⟨e,w⟩ := lft
    exact ⟨_,w.prepend (reversePath q) (G.sym adj) d.symm⟩
  · obtain ⟨i,j,A,B,ord,l,r,s,eq⟩ := splitEdge q hit
    have rgt : ∃ e, Forward u b f.2 W e := by
      rcases ord with ⟨l1,l2⟩|⟨l1,l2⟩
      · have ri : u.pr.col.red i := l1 ▸ mg.2.2.1
        subst W
        obtain ⟨e,w⟩ := tail l (fun z k => Or.inr (Or.inl k))
          (fun z k => Or.inr (Or.inl (Or.inl k))) ri mf.2.2.2
        rw [glue_rev]
        have ij : u.cyc.e (i,j) :=
          edges _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
        exact ⟨_,w.prepend (reversePath r) (G.sym (cy_adj u.best.1 ij)) s.symm⟩
      · subst i; subst j; subst W
        rw [glue_rev]
        exact ⟨_,mg,_,_,reversePath r,reversePath l,s.symm,rfl⟩
    obtain ⟨e,w⟩ := rgt
    exact ⟨_,w.append (reversePath p) (G.sym adj) d.symm⟩
  exact (ne (same_mat h.mat mf.1 mg.1 o)).elim

theorem outside_cross (p : Path G.adj a b P) (edges : ∀ e, P.e e → u.cyc.e e)
    (nf : ¬P.e f) (ng : ¬P.e g) : Across u.cyc f g a b := by
  intro S step
  induction p with
  | one => exact Iff.rfl
  | @join a b c d A B l r e dis i j =>
    have left := i (fun _ t => edges _ (Or.inl t)) (fun t => nf (Or.inl t)) (fun t => ng (Or.inl t))
    have right := j (fun _ t => edges _ (Or.inr (Or.inl t)))
      (fun t => nf (Or.inr (Or.inl t))) (fun t => ng (Or.inr (Or.inl t)))
    exact left.trans ((step b c (edges _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
      (fun t => nf (Or.inr (Or.inr t))) (fun t => ng (Or.inr (Or.inr t)))).trans right)

theorem Forward.parts (r : Forward u a b P f) (edges : ∀ e, P.e e → u.cyc.e e)
    (ng : ¬P.e g) : Across u.cyc f g a f.1 ∧ Across u.cyc f g f.2 b := by
  obtain ⟨_,U,W,p,q,d,rfl⟩ := r
  exact ⟨outside_cross p (fun e t => edges _ (Or.inl t))
    (fun h => d _ (p.inc h).2 q.ends.1) (fun h => ng (Or.inl h)),
    outside_cross q (fun e t => edges _ (Or.inr (Or.inl t)))
    (fun h => d _ p.ends.2 (q.inc h).1) (fun h => ng (Or.inr (Or.inl h)))⟩

theorem two_way (l : Forward u a x P f) (r : Forward u y b Q g)
    (p : Path G.adj a x P) (q : Path G.adj y b Q) (dis : Apart P.v Q.v)
    (es : ∀ i, P.e i ∨ Q.e i → u.cyc.e i)
    (ab : OnSegment G M u.cyc a b) (xy : OnSegment G M u.cyc x y) :
    Across u.cyc f g f.2 g.1 ∧ Across u.cyc g f g.2 f.1 := by
  obtain ⟨s,t⟩ := l.parts (g := g) (fun i he => es _ (Or.inl he))
    (fun e => dis _ (p.inc e).1 (q.inc r.hit).1)
  obtain ⟨v,w⟩ := r.parts (g := f) (fun i he => es _ (Or.inr he))
    (fun e => dis _ (p.inc l.hit).1 (q.inc e).1)
  exact ⟨(t.join (segment_cross xy l.1.1 r.1.1)).join v.flipEdges,
    (w.join (segment_cross ab r.1.1 l.1.1).sym).join s.flipEdges⟩

theorem exactly_two {f g : Edge n} (ne : f ≠ g) (C : Trace n)
    (nd : M.Nodup) (mf : f ∈ M) (mg : g ∈ M)
    (all : ∀ i ∈ M, C.e i ↔ i=f ∨ i=g) : score C M = 2 := by
  classical
  have count : ∀ L : Matching n, L.Nodup → (∀ i ∈ L, C.e i ↔ i=f ∨ i=g) →
      score C L = (if f ∈ L then 1 else 0) + (if g ∈ L then 1 else 0) := by
    intro L
    induction L with
    | nil => simp [score]
    | cons z L ih =>
      intro d t
      obtain ⟨no,h⟩ := List.nodup_cons.mp d
      rw [score,ih h (fun i hi => t _ (List.mem_cons_of_mem _ hi))]
      have w := t z (by simp)
      by_cases a : z=f
      · subst z
        simp [w,ne.symm,no]
      by_cases b : z=g
      · subst z
        simp [w,ne,no,Nat.add_comm]
      simp [w,a,b,Ne.symm a,Ne.symm b]
  simpa [mf,mg] using count M nd all

def Chosen (A : ArcPair u a b x y) :=
  ∃ f g, MixedAt u f ∧ MixedAt u g ∧ A.L.e f ∧ A.R.e g ∧
    (u.mixed = 2 ∨ Across u.cyc f g f.2 g.1 ∧ Across u.cyc g f g.2 f.1)

theorem reverse_seg (t : OnSegment G M u.cyc a b) : OnSegment G M u.cyc b a := by
  let H : Graph n := ⟨SegRel u,fun h =>
    ⟨⟨G.sym h.1.1,fun e m o => h.1.2 _ m (flip.mp o)⟩,reverse_cycle u.best.1 h.2⟩,
    fun v h => G.ir v h.1.1⟩
  obtain ⟨ha,hb,P,p⟩ := t
  exact ⟨hb,ha,_,reversePath (G := H) p⟩

theorem choose_pair (h : Hyp G M) (normal : Normal u) (A : ArcPair u a b x y)
    (ra : u.pr.col.red a) (rb : u.pr.col.red b)
    (bx : u.pr.col.blue x) (by' : u.pr.col.blue y)
    (ab : OnSegment G M u.cyc a b) (xy : OnSegment G M u.cyc x y) : Chosen A := by
  have vl := fun i hi => A.sub i (Or.inl hi)
  have vr := fun i hi => A.sub i (Or.inr hi)
  have el := fun i hi => A.edges i (Or.inl hi)
  have er := fun i hi => A.edges i (Or.inr hi)
  obtain ⟨f,l⟩ := find_forward normal A.l vl el ra bx
  obtain ⟨g,r⟩ := find_forward normal (reversePath A.r) vr er rb by'
  by_cases extra : ∃ i, MixedAt u i ∧ i ≠ f ∧ i ≠ g
  · obtain ⟨i,m,ni,nj⟩ := extra
    rcases A.keep i m.1 (fun e => u.missed (e ▸ m.2.1)) with hit|hit
    · obtain ⟨e,q⟩ := backward_of_second h normal l vl el m hit ni
      obtain ⟨c,d⟩ := two_way r q (reversePath A.r) (reversePath A.l) A.dis.symm
        (fun i t => A.edges _ t.symm) (by exact reverse_seg ab) (by exact reverse_seg xy)
      exact ⟨_,_,q.1,r.1,q.hit,r.hit,Or.inr ⟨d,c⟩⟩
    obtain ⟨e,q⟩ := backward_of_second h normal r vr er m hit nj
    exact ⟨_,_,l.1,q.1,l.hit,q.hit,Or.inr (two_way l q A.l A.r A.dis A.edges ab xy)⟩
  refine ⟨_,_,l.1,r.1,l.hit,r.hit,Or.inl ?_⟩
  have ne : f ≠ g := by
    intro eq; subst g; exact A.dis _ (A.l.inc l.hit).1 (A.r.inc r.hit).1
  unfold Choice.mixed
  apply exactly_two ne _ (matching_nd h.mat) l.1.1 r.1.1
  intro i mi
  constructor
  · rintro ⟨hit,col⟩
    have m : MixedAt u i := ⟨mi,hit,col.resolve_right (normal i mi hit)⟩
    by_cases eq : i=f
    · exact Or.inl eq
    exact Or.inr (Classical.byContradiction fun no => extra ⟨_,m,eq,no⟩)
  · rintro (eq|eq)
    · subst i; exact ⟨l.1.2.1,Or.inl l.1.2.2⟩
    subst i; exact ⟨r.1.2.1,Or.inl r.1.2.2⟩
end LW
