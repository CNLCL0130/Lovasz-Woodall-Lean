import LovaszWoodall.OpenPath
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P : Trace n} {f g : Edge n}
  {u : Choice G M} {a b x y : V n}

theorem same_mat (h : IsMatching G M) (mf : f ∈ M) (mg : g ∈ M)
    (o : Same g f.1 f.2) : g = f := by
  induction M with
  | nil => simp at mf
  | cons e L ih =>
    obtain ⟨d,r⟩ := List.pairwise_cons.mp h.2
    rcases List.mem_cons.mp mf with rfl|l <;> rcases List.mem_cons.mp mg with rfl|t
    · rfl
    · have z := d g t
      exact o.elim (fun k => (z.1 k.1.symm).elim) (fun k => (z.2.2.1 k.1.symm).elim)
    · have z := d f l
      exact o.elim (fun k => (z.1 k.1).elim) (fun k => (z.2.1 k.1).elim)
    · exact ih ⟨fun i hi => h.1 i (List.mem_cons_of_mem _ hi),r⟩ l t

theorem only_one (nd : M.Nodup) (h : ∀ g ∈ M, C.e g → g = f) : score C M ≤ 1 := by
  induction M with
  | nil => exact Nat.zero_le _
  | cons g L ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    have t : ∀ z ∈ L, C.e z → z = f := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [score]
    split
    · have eq := h g (by simp) (by assumption)
      have zero : ∀ S : Matching n, (∀ e ∈ S, ¬ C.e e) → score C S = 0 := by
        intro S
        induction S with
        | nil => exact fun _ => rfl
        | cons e S k =>
          intro hs
          rw [score,if_neg (hs _ (by simp)),k (fun w hw => hs w (List.mem_cons_of_mem _ hw))]
      rw [zero L (fun e he ce => ne (((t e he ce).trans eq.symm) ▸ he))]
      decide
    · exact Nat.zero_add _ ▸ ih d t

theorem path_unique (p : Path G.adj a b P) (h : P.e (a,x)) (k : P.e (a,y)) : x = y := by
  rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,az,na,rfl⟩
  · exact False.elim h
  have uniq : ∀ t, (glue (point a) Q a z).e (a,t) → t=z := by
    intro t hit
    change False ∨ Q.e (a,t) ∨ (a=a ∧ t=z) ∨ (a=z ∧ t=a) at hit
    rcases hit with e|e|e|e
    · contradiction
    · exact (na (q.inc e).1).elim
    · exact e.2
    · exact e.2.trans e.1
  exact (uniq _ h).trans (uniq _ k).symm

structure CoreCut (u : Choice G M) (f : Edge n) where
  s : V n
  t : V n
  P : Trace n
  left : Nat
  right : Nat
  path : Path G.adj t s P
  part : ∀ v, P.v v → u.cyc.v v
  size : u.cyc.size = P.size + 2 + left + right
  inc : f ∈ M
  seen : u.cyc.e f
  excludes : ¬ P.v f.1 ∧ ¬ P.v f.2
  kept : ∀ g ∈ M, g ≠ f → g ≠ u.edge → P.e g
  se : G.adj s u.edge.1
  et : G.adj u.edge.2 t
def CoreCut.newCycle (r : CoreCut u f) : Trace n :=
  close (glue r.P (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2)
    r.s u.edge.1) r.t u.edge.2

theorem CoreCut.swap (r : CoreCut u f) (h : Hyp G M) :
    Cycle G.adj r.newCycle ∧ Good M r.newCycle ∧
    score r.newCycle M + 1 = M.length ∧ ¬ r.newCycle.e f ∧
    r.newCycle.size = r.P.size + 2 := by
  have e := h.mat.1 u.edge u.inside
  have sep : Apart (point u.edge.1).v (point u.edge.2).v := by
    intro z a b
    have eq : u.edge.1 = u.edge.2 := Eq.trans (Eq.symm a) b
    rw [eq] at e
    exact G.ir _ e
  have q := (Path.one _).join (.one _) e sep
  have dis : Apart r.P.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v := by
    intro z hz t
    change z = u.edge.1 ∨ z = u.edge.2 at t
    rcases t with eq|eq
    · exact u.off.1 (eq ▸ r.part z hz)
    · exact u.off.2 (eq ▸ r.part z hz)
  have cy : Cycle G.adj r.newCycle := by
    exact ⟨_,_,_,r.path.join q r.se dis,r.et,by
      have := r.path.size_pos
      simp only [glue,point]; omega,rfl⟩
  have outside : ∀ z, u.cyc.v z → ¬ r.P.v z → ¬ r.newCycle.v z := by
    intro z hz hp t
    change r.P.v z ∨ z = u.edge.1 ∨ z = u.edge.2 at t
    rcases t with w|w|w
    · exact hp w
    · exact u.off.1 (w ▸ hz)
    · exact u.off.2 (w ▸ hz)
  have old := u.best.1.inc r.seen
  have off := And.intro (outside _ old.1 r.excludes.1) (outside _ old.2 r.excludes.2)
  have miss : ¬ r.newCycle.e f := fun he => off.1 (cy.inc he).1
  have keep : ∀ g ∈ M, g ≠ f → r.newCycle.e g := by
    intro g hg ne
    by_cases eq : g = u.edge
    · subst g
      exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inl (Or.inl (r.kept g hg ne eq))
  have good : Good M r.newCycle := by
    intro g hg
    by_cases eq : g = f
    · subst g; exact Or.inr off
    · exact Or.inl (keep g hg eq)
  exact ⟨cy,good,one_missing_score (matching_nd h.mat) r.inc miss keep,miss,rfl⟩

def EndHit (G : Graph n) (M : Matching n) (C : Trace n) (a t s : V n) :=
  s ≠ a ∧ OnSegment G M C a s ∧ G.adj t s

theorem tight_switch (h : Hyp G M) (k : 3 ≤ M.length) (minim : Shortest u)
    (mf : f ∈ M) (seen : u.cyc.e f) (p : Path G.adj f.1 f.2 P)
    (eq : u.cyc = close P f.1 f.2)
    (l : EndHit G M u.cyc f.1 u.edge.1 x) (r : EndHit G M u.cyc f.2 u.edge.2 y) :
    ∃ D : CoreCut u f, D.s = x ∧ D.t = y ∧ D.left = 0 ∧ D.right = 0 ∧
      P.e (f.1,x) ∧ P.e (f.2,y) ∧
      (∀ z, P.v z → z ≠ f.1 → z ≠ f.2 → D.P.v z) ∧
      (∀ i j, P.e (i,j) → i ≠ f.1 → j ≠ f.1 → i ≠ f.2 → j ≠ f.2 → D.P.e (i,j)) ∧ (∀ i, D.P.e i → P.e i) := by
  have many := u.single
  have other : ∃ g ∈ M, P.e g := by
    apply Classical.byContradiction
    intro no
    have le : score u.cyc M ≤ 1 := by
      apply only_one (f := f) (matching_nd h.mat)
      intro g mg hit
      rw [eq] at hit
      exact same_mat h.mat mf mg (Or.resolve_left hit (fun pg => no ⟨g,mg,pg⟩))
    omega
  obtain ⟨g,mg,hg⟩ := other
  have wx := segWalk l.2.1 eq mf
  have wy := segWalk r.2.1 eq mf
  obtain ⟨Q,q,sub,es,keep,reach,_,_,d⟩ := shave p wx mg hg
  obtain ⟨na,lt,e⟩ := d l.1
  obtain ⟨T,t,sub',es',keep',_,_,_,d'⟩ := shave (reversePath q) (reach y wy) mg (keep _ mg hg)
  obtain ⟨nb,lt',e'⟩ := d' r.1
  have sz : u.cyc.size = P.size := by rw [eq]; rfl
  have inc : ∀ v, T.v v → u.cyc.v v := by
    rw [eq]; exact fun v hv => sub v (sub' v hv)
  have kept : ∀ i ∈ M, i ≠ f → i ≠ u.edge → T.e i := by
    intro i mi ni nu
    apply keep' _ mi
    apply keep _ mi
    have hit : u.cyc.e i := by
      obtain ⟨z,_,_,uniq⟩ := missing u.single
      exact Classical.byContradiction (fun no =>
        nu ((uniq _ mi no).trans (uniq _ u.inside u.missed).symm))
    rw [eq] at hit
    exact Or.resolve_right hit (fun o => ni (same_mat h.mat mf mi o))
  let D : CoreCut u f := ⟨x,y,T,P.size-Q.size-1,Q.size-T.size-1,t,inc,by omega,
    mf,seen,⟨fun z => na (sub' _ z),nb⟩,kept,G.sym l.2.2,r.2.2⟩
  obtain ⟨cy,good,one,_,order⟩ := D.swap h
  have bound := minim _ cy good one
  rw [order] at bound
  change u.cyc.size ≤ T.size + 2 at bound
  obtain ⟨he,_,vs,eds⟩ := e (by omega)
  obtain ⟨he',_,vs',eds'⟩ := e' (by omega)
  exact ⟨D,rfl,rfl,by show P.size-Q.size-1 = 0; omega,
    by show Q.size-T.size-1 = 0; omega,he,es _ he',
    fun z hz i j => vs' z (vs z hz i) j,
    (fun i j a b c => eds' i j (eds i j a b c)),fun i hi => es i (es' i hi)⟩

theorem force_end {t : V n} (p : Path G.adj a b P)
    (two : TwoAttachments G M C a t)
    (all : ∀ s, EndHit G M C a t s → P.e (a,s)) : G.adj t a := by
  obtain ⟨v,w,ne,hv,hw,ev,ew⟩ := two
  by_cases av : v = a
  · exact av ▸ ev
  by_cases aw : w = a
  · exact aw ▸ ew
  exact (ne (path_unique p (all v ⟨av,hv,ev⟩) (all w ⟨aw,hw,ew⟩))).elim

def shortTail (e : G.adj a b) (x : V n) : Tail G a b x x 0 :=
  ⟨fun i => if i = 0 then b else x,rfl,rfl,rfl,⟨0,by decide,e⟩⟩

theorem extract_cut (h : Hyp G M) (k : 3 ≤ M.length) (minim : Shortest u)
    (mf : f ∈ M) (seen : u.cyc.e f) (red : u.pr.col.red f.1)
    (blue : u.pr.col.blue f.2) :
    ∃ D : Cut u f, u.cyc.e (f.1,D.x) ∧ u.cyc.e (f.2,D.y) ∧
      D.x ≠ f.2 ∧ D.y ≠ f.1 ∧
      (∀ z, u.cyc.v z → z ≠ f.1 → z ≠ f.2 → D.P.v z) ∧
      (∀ i j, u.cyc.e (i,j) → i ≠ f.1 → j ≠ f.1 → i ≠ f.2 → j ≠ f.2 → D.P.e (i,j)) ∧ (∀ i, D.P.e i → u.cyc.e i) := by
  obtain ⟨P,p,eq⟩ := openEdge u.best.1 seen
  have left := u.pr.redTwo _ red
  have right := u.pr.blueTwo _ blue
  obtain ⟨s,ns,ss,es⟩ := other_attachment left
  obtain ⟨t,nt,st,et⟩ := other_attachment right
  have ls : EndHit G M u.cyc f.1 u.edge.1 s := ⟨ns,ss,es⟩
  have rt : EndHit G M u.cyc f.2 u.edge.2 t := ⟨nt,st,et⟩
  have main := fun x y => @tight_switch _ _ _ P f u x y h k minim mf seen p eq
  have af : G.adj u.edge.1 f.1 := by
    apply force_end p left
    intro z hz
    obtain ⟨_,_,_,_,_,hit,_⟩ := main z t hz rt
    exact hit
  have bf : G.adj u.edge.2 f.2 := by
    apply force_end (reversePath p) right
    intro z hz
    obtain ⟨_,_,_,_,_,_,hit,_⟩ := main s z ls hz
    exact hit
  obtain ⟨B,l,r,l0,r0,hs,ht,vs,eds,back⟩ := main s t ls rt
  have size := B.size
  rw [l0,r0] at size
  let D : Cut u f := ⟨s,t,B.P,0,0,by rw [← l,← r]; exact B.path,B.part,size,mf,seen,
    B.excludes,B.kept,G.sym es,et,s,t,shortTail af s,shortTail bf t⟩
  refine ⟨D,by rw [eq]; exact Or.inl hs,by rw [eq]; exact Or.inl ht,?_,?_,?_⟩
  · intro et
    exact B.excludes.2 (et ▸ D.path.ends.2)
  · intro es
    exact B.excludes.1 (es ▸ D.path.ends.1)
  · constructor
    · rw [eq]; exact vs
    · refine ⟨?_,by rw [eq]; exact fun i h => Or.inl (back _ h)⟩
      intro i j he ni nj mi mj
      rw [eq] at he
      exact eds i j (Or.resolve_right he (fun o =>
        o.elim (fun t => ni t.1) (fun t => mi t.1))) ni nj mi mj
end LW
