import LovaszWoodall.Transport
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n} {f g : Edge n}
  {u v : Choice G M} {a b x y z t : V n}

theorem path_adj (p : Path G.adj a b P) (e : P.e (x,y)) : G.adj x y := by
  induction p with
  | one => exact False.elim e
  | @join a b c d A B _ _ bc _ i j =>
    change A.e (x,y) ∨ B.e (x,y) ∨ (x=b ∧ y=c) ∨ (x=c ∧ y=b) at e
    rcases e with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact i e
    · exact j e
    · exact bc
    · exact G.sym bc

theorem cy_adj (cy : Cycle G.adj C) (e : C.e (x,y)) : G.adj x y := by
  obtain ⟨a,b,P,p,ba,_,rfl⟩ := cy
  change P.e (x,y) ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a) at e
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact path_adj p e
  · exact G.sym ba
  · exact ba

theorem along (p : Path G.adj a b P) (sub : ∀ e, P.e e → C.e e)
    (none : ∀ e ∈ M, ¬ P.e e) :
    Path (fun i j => Minus G M i j ∧ C.e (i,j)) a b P := by
  induction p with
  | one => exact .one _
  | @join a b c d A B p q bc dis i j =>
    refine .join (i (fun e h => sub e (Or.inl h)) (fun e he h => none e he (Or.inl h)))
      (j (fun e h => sub e (Or.inr (Or.inl h))) (fun e he h => none e he (Or.inr (Or.inl h))))
      ⟨⟨bc,fun e he t => none e he (Or.inr (Or.inr t))⟩,
      sub _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩ dis

/-- On the exchanged cycle, the only boundary edge of U other than
    the matching edge at t is incident with x. An internal matching
    edge separates t from x, so a segment path cannot leave U. -/
theorem localize (p : Path G.adj x t U) (mg : g ∈ M) (hit : U.e g)
    (hz : OnSegment G M C t z)
    (gate : ∀ i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j) ∨ i = x) :
    WalkIn M U t z := by
  let A : Region n := fun i => WalkIn M U t i
  have sub : ∀ i, A i → U.v i :=
    fun i h => h U.v p.ends.2 (fun _ _ _ e _ => (p.inc e).2)
  have move : ∀ i j, A i → C.e (i,j) → Free M i j → A j := by
    intro i j ai e fr
    rcases gate i j (sub i ai) e fr with h|h
    · exact fun S hs step => step _ _ (ai S hs step) h fr
    · subst i; exact (barrier (reversePath p) mg hit ai).elim
  obtain ⟨_,_,T,q⟩ := hz
  have prop : ∀ {i j L}, Path (fun i j => Minus G M i j ∧ C.e (i,j)) i j L → A i → A j := by
    intro i j L r
    induction r with
    | one => exact id
    | join _ _ e _ i j => exact fun k => j (move _ _ (i k) e.2 e.1.2)
  exact prop q (fun _ h _ => h)

theorem wrong_side {X Y T S F K B : V n}
    (p : Path G.adj X T U) (q : Path G.adj S Y W) (dis : Apart U.v W.v)
    (inside : ∀ i, U.v i ∨ W.v i → u.cyc.v i)
    (sub : ∀ i, U.e i → u.cyc.e i)
    (old : ¬ Attach G M u.cyc T B) (bx : G.adj B X)
    (new : TwoAttachments G M C T F)
    (gate : ∀ i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j) ∨ i = X)
    (kf : G.adj K F) (yk : G.adj Y K) (ts : G.adj T S)
    (inK : u.cyc.v K) (inF : u.cyc.v F)
    (ko : ¬ U.v K ∧ ¬ W.v K) (fo : ¬ U.v F ∧ ¬ W.v F)
    (cov : ∀ i ∈ M, i ≠ u.edge → U.e i ∨ W.e i ∨ Same i T S ∨ Same i K F) :
    Nonempty (WrongWay u X F T) := by
  have has : ∃ i ∈ M, U.e i := by
    apply Classical.byContradiction
    intro no
    exact old ⟨X,⟨inside _ (Or.inl p.ends.2),inside _ (Or.inl p.ends.1),_,
      along (reversePath p) sub (fun e m h => no ⟨e,m,h⟩)⟩,bx⟩
  obtain ⟨g,mg,hg⟩ := has
  obtain ⟨z,ne,sz,fz⟩ := other_attachment new
  obtain ⟨R,r,part,_,keep,_,_,_,cut⟩ :=
    shave (reversePath p) (localize p mg hg sz gate) mg hg
  have nt := (cut ne).1
  have sep : Apart (point T).v W.v := by
    intro i hi wi
    exact dis T p.ends.2 ((show i=T from hi) ▸ wi)
  have kfsep : Apart (point K).v (point F).v := by
    intro i h l
    have eq : K = F := Eq.trans (Eq.symm h) l
    exact G.ir F (eq ▸ kf)
  have join : Apart (glue (point T) W T S).v (glue (point K) (point F) K F).v := by
    intro i hi hv
    rcases (show i=K ∨ i=F from hv) with rfl|rfl
    · exact Or.elim hi (fun e => ko.1 ((show _ = T from e).symm ▸ p.ends.2)) ko.2
    · exact Or.elim hi (fun e => fo.1 ((show _ = T from e).symm ▸ p.ends.2)) fo.2
  have w := ((Path.one T).join q ts sep).join
    ((Path.one K).join (.one F) kf kfsep) yk join
  refine ⟨⟨z,_,_,reversePath r,reversePath w,fun i h => inside _ (Or.inl (part i h)),
    ?_,?_,G.sym fz,?_⟩⟩
  · intro i hi
    change (i=T ∨ W.v i) ∨ i=K ∨ i=F at hi
    rcases hi with (rfl|h)|rfl|rfl
    · exact inside _ (Or.inl p.ends.2)
    · exact inside _ (Or.inr h)
    · exact inK
    · exact inF
  · intro i ri hi
    change (i=T ∨ W.v i) ∨ i=K ∨ i=F at hi
    rcases hi with (rfl|h)|rfl|rfl
    · exact nt ri
    · exact dis _ (part _ ri) h
    · exact ko.1 (part _ ri)
    · exact fo.1 (part _ ri)
  · intro i mi ni
    rcases cov i mi ni with h|h|h|h
    · exact Or.inl (keep _ mi h)
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))

def Parallel (r : Cut u f) (g : Edge n) :=
  ∃ U W, Path G.adj r.t g.1 U ∧ Path G.adj g.2 r.s W ∧
    Apart U.v W.v ∧ r.P = glue U W g.1 g.2

theorem gate_side {T S X Y A B : V n}
    (dis : Apart U.v W.v) (other : Path G.adj S Y W) (na : ¬ U.v A) (nb : ¬ U.v B)
    (m : g ∈ M) (o : Same g T S)
    (edges : ∀ e, C.e e → U.e e ∨ W.e e ∨ Same e T S ∨ Same e A B ∨
      Same e Y A ∨ Same e X B) :
    ∀ i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j) ∨ i = X := by
  intro i j hi he fr
  rcases edges _ he with h|h|h|h|h|h
  · exact Or.inl h
  · exact (dis i hi (other.inc h).1).elim
  · rcases (show (i=T ∧ j=S) ∨ (i=S ∧ j=T) from h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (fr _ m o).elim
    · exact (fr _ m (flip.mp o)).elim
  · rcases (show (i=A ∧ j=B) ∨ (i=B ∧ j=A) from h) with e|e
    · exact (na (e.1 ▸ hi)).elim
    · exact (nb (e.1 ▸ hi)).elim
  · rcases (show (i=Y ∧ j=A) ∨ (i=A ∧ j=Y) from h) with e|e
    · exact (dis Y (e.1 ▸ hi) other.ends.2).elim
    · exact (na (e.1 ▸ hi)).elim
  · rcases (show (i=X ∧ j=B) ∨ (i=B ∧ j=X) from h) with e|e
    · exact Or.inr e.1
    · exact (nb (e.1 ▸ hi)).elim

theorem parallel_data (h : Hyp G M) (s : Shortest u)
    {r : Cut u f} (hr : ExactCut r)
    (mg : MixedAt u g) (ord : Parallel r g)
    (eq : v.cyc = r.newCycle) (ve : v.edge = f) :
    ColorData u r.y f.2 g.1 (u.pr.col.red g.1) (v.pr.col.red g.1) ∧
    ColorData u r.x f.1 g.2 (u.pr.col.blue g.2) (v.pr.col.blue g.2) := by
  obtain ⟨U,W,p,q,dis,split⟩ := ord
  obtain ⟨sx,ty,_,_,ax,by',_⟩ := switch48 h s r
  have inP : ∀ z, U.v z ∨ W.v z → u.cyc.v z := by
    intro z hz; apply r.part; rw [split]; exact hz
  have sub : ∀ i, U.e i ∨ W.e i → u.cyc.e i := by
    intro i hi
    apply hr.2.2.2.2.2.2
    rw [split]
    exact Or.imp_right Or.inl hi
  have off : ∀ z, ¬ r.P.v z → ¬U.v z ∧ ¬W.v z := by
    rw [split]; exact fun _ no => ⟨fun e => no (Or.inl e),fun e => no (Or.inr e)⟩
  have extL := off _ r.excludes.1
  have extR := off _ r.excludes.2
  have oa : ¬r.P.v u.edge.1 := fun z => u.off.1 (r.part _ z)
  have ob : ¬r.P.v u.edge.2 := fun z => u.off.2 (r.part _ z)
  have cov : ∀ i ∈ M, i ≠ u.edge → U.e i ∨ W.e i ∨ Same i g.1 g.2 ∨ Same i f.1 f.2 := by
    intro i mi ne
    by_cases e : i = f
    · subst i; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have hi := r.kept _ mi e ne
    rw [split] at hi
    exact Or.imp_right (Or.imp_right Or.inl) hi
  have edges : ∀ i, v.cyc.e i → U.e i ∨ W.e i ∨ Same i g.1 g.2 ∨
      Same i u.edge.1 u.edge.2 ∨ Same i r.s u.edge.1 ∨ Same i r.t u.edge.2 := by
    rw [eq]
    intro i hi
    change (r.P.e i ∨ (False ∨ False ∨ Same i u.edge.1 u.edge.2) ∨
      Same i r.s u.edge.1) ∨ Same i r.t u.edge.2 at hi
    rw [split] at hi
    simp only [glue,or_assoc,false_or] at hi
    exact hi
  have seen : v.cyc.e g := by
    rw [eq]; apply Or.inl; apply Or.inl; rw [split]
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have ef := u.best.1.inc r.seen
  have fg := h.mat.1 _ r.inc
  have gg := h.mat.1 _ mg.1
  have adjx := cy_adj u.best.1 hr.1
  have adjy := cy_adj u.best.1 hr.2.1
  rw [← sx] at adjx ax
  rw [← ty] at adjy by'
  constructor
  · right
    intro red no
    have wrong := v.pr.blueTwo _ (((v.pr.col.part _).mp (v.best.1.inc seen).1).resolve_left no)
    rw [ve] at wrong
    have ban : ¬ Attach G M u.cyc g.1 u.edge.2 :=
      fun t => u.pr.col.apart _ red ((u.pr.blueSeg _).mpr t)
    rw [← ty]
    exact wrong_side p q dis inP (fun i e => sub i (Or.inl e)) ban by' wrong
      (gate_side dis q (off _ oa).1 (off _ ob).1 mg.1 (Or.inl ⟨rfl,rfl⟩) edges)
      fg (G.sym adjx) gg ef.1 ef.2 extL extR cov
  · right
    intro blue no
    have wrong := v.pr.redTwo _ (((v.pr.col.part _).mp (v.best.1.inc seen).2).resolve_right no)
    rw [ve] at wrong
    have ban : ¬ Attach G M u.cyc g.2 u.edge.1 :=
      fun t => u.pr.col.apart _ ((u.pr.redSeg _).mpr t) blue
    rw [← sx]
    apply wrong_side (reversePath q) (reversePath p) dis.symm
      (fun z hz => inP z hz.symm) (fun i e => sub _ (Or.inr e)) ban ax wrong _
      (G.sym fg) (G.sym adjy) (G.sym gg) ef.2 ef.1 extR.symm extL.symm
    · intro i mi ne
      rcases cov i mi ne with a|a|a|a
      · exact Or.inr (Or.inl a)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl (flip.mp a)))
      · exact Or.inr (Or.inr (Or.inr (flip.mp a)))
    · apply gate_side dis.symm (reversePath p) (off _ ob).2 (off _ oa).2 mg.1
        (Or.inr ⟨rfl,rfl⟩)
      intro i hi
      rcases edges i hi with e|e|e|e|e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl (flip.mp e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (flip.mp e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
end LW
