import LovaszWoodall.Saturate
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C D P : Trace n}
  {x y s t a b : V n} {f g e : Edge n} {Z : Region n}
open Classical

theorem score_reorder (T : Trace n) {L : Matching n} (p : M.Perm L) :
    score T M = score T L := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [score,ih]
  | swap => simp only [score]; omega
  | trans _ _ i j => exact i.trans j

theorem gain_one (nd : M.Nodup) (me : e ∈ M) (ce : C.e e)
    (mf : f ∈ M) (mg : g ∈ M) (fg : g ≠ f)
    (cf : ¬ C.e f) (cg : ¬ C.e g) (df : D.e f) (dg : D.e g)
    (keep : ∀ i ∈ M, i ≠ e → C.e i → D.e i) : score C M < score D M := by
  letI : BEq (Edge n) := instBEqOfDecidableEq
  have fe : f ≠ e := fun eq => cf (eq.symm ▸ ce)
  have ge : g ≠ e := fun eq => cg (eq.symm ▸ ce)
  have p := List.perm_cons_erase me
  have q := List.perm_cons_erase ((List.mem_erase_of_ne fe).mpr mf)
  have r := List.perm_cons_erase ((List.mem_erase_of_ne fg).mpr
    ((List.mem_erase_of_ne ge).mpr mg))
  have perm := p.trans ((q.trans (r.cons f)).cons e)
  have le := (score_mono (C:=C) (D:=D) (M:=((M.erase e).erase f).erase g) (by
    intro i mi
    have m := List.mem_of_mem_erase (List.mem_of_mem_erase mi)
    exact keep _ (List.mem_of_mem_erase m) (fun eq => nd.not_mem_erase (eq ▸ m)))).1
  rw [score_reorder C perm,score_reorder D perm]
  simp only [score,if_neg cf,if_neg cg,if_pos ce,if_pos df,if_pos dg]
  omega

structure Side44 (G : Graph n) (M : Matching n) (Z : Region n) (s : V n) where
  X : List (V n)
  F : List (V n)
  Y : List (V n)
  size : F.length + Y.length ≤ M.length
  nd : X.Nodup
  src : Z s
  other : s ∉ Y
  inside : ∀ i ∈ Y, Z i
  out : ∀ i ∈ X, ¬ Z i
  outer : ∀ i ∈ F, ¬ Z i
  free : ∀ i ∈ M, i.1 ∉ X ∧ i.2 ∉ X
  dis : ∀ i ∈ F, i ∉ X
  U : List (V n)
  budget : U.length + F.length ≤ M.length
  member : s ∈ U
  zone : ∀ i ∈ U, Z i
  loc : ∀ w ∈ X, ∀ v, G.adj w v → v ∈ U ∨ v ∈ F ∨ v ∈ X
  near : ∀ v, G.adj s v → v ∈ X ∨ v ∈ F ∨ v ∈ Y

theorem Side44.move (A : Side44 G M Z s) (h : Hyp G M) (mx : Maximal G M)
    (p : Path G.adj y x P) (ne : x ≠ y) (off : Apart P.v Z)
    (fx : x ∈ A.F) (ny : y ∉ A.X) :
    ∃ v Q, Path G.adj y v Q ∧ v ≠ y ∧ G.adj s v ∧ (v ∈ A.F ∨ v ∈ A.X) ∧
      Apart Q.v Z ∧ (∀ i, Q.v i → P.v i ∨ i ∈ A.X) ∧
      ∀ i ∈ M, P.e i → Q.e i := by
  by_cases a : G.adj s x
  · exact ⟨_,_,p,ne,a,.inl fx,off,fun _ m => .inl m,fun _ _ m => m⟩
  have nx := off _ p.ends.2
  obtain ⟨B,c,l⟩ := deficit_set (s:=s) (z:=x) h.conn A.size (fun eq => nx (eq ▸ A.src)) a
    (A.dis _ fx) (fun m => nx (A.inside _ m)) (fun m => A.out _ m A.src) A.other A.near
  have all := Fan.complete_to h mx A.budget A.free
    (fun i u m => A.out i m (A.zone _ u)) A.dis A.loc
  obtain ⟨v,Q,q,nv,sv,m,sub,k⟩ := adjust36 p ne fx (A.dis _ fx) ny A.nd
    (fun i m j b => all i m j (.inr b)) (fun i m => G.sym (all i m s (.inl A.member)))
    (fun w hw i hi e => (A.loc w hw i e).resolve_left (fun u => off _ hi (A.zone _ u))) c l
  exact ⟨_,_,q,nv,sv,m,fun i hi => (sub i hi).elim (off _) (A.out _),sub,
    fun i mi pi => k i pi (A.free _ mi).1 (A.free _ mi).2⟩

def Across44 (A : Side44 G M Z s) (B : Side44 G M Z t) :=
  ∀ v ∈ A.F, v ∉ B.X

theorem move_twice (A : Side44 G M Z s) (B : Side44 G M Z t) (h : Hyp G M) (mx : Maximal G M)
    (p : Path G.adj y x P) (ne : x ≠ y) (off : Apart P.v Z)
    (fx : x ∈ A.F) (fy : y ∈ B.F) (ab : Across44 A B) (ba : Across44 B A)
    (dis : ∀ v ∈ A.X, v ∉ B.X) :
    ∃ u v Q, Path G.adj v u Q ∧ u ≠ v ∧ G.adj s u ∧ G.adj t v ∧ Apart Q.v Z ∧
      (∀ i ∈ M, (Q.v i.1 → P.v i.1) ∧ (Q.v i.2 → P.v i.2)) ∧
      ∀ i ∈ M, P.e i → Q.e i := by
  obtain ⟨u,R,r,uy,su,m,d,l,k⟩ := A.move h mx p ne off fx (ba _ fy)
  obtain ⟨v,Q,q,vu,tv,_,d',l',k'⟩ := B.move h mx (reversePath r) uy.symm d fy
    (m.elim (ab _) (dis _))
  refine ⟨_,_,_,reversePath q,vu.symm,su,tv,d',?_,fun i mi a => k' i mi (k i mi a)⟩
  intro i mi
  exact ⟨fun a => (l _ ((l' _ a).resolve_right (B.free _ mi).1)).resolve_right (A.free _ mi).1,
    fun a => (l _ ((l' _ a).resolve_right (B.free _ mi).2)).resolve_right (A.free _ mi).2⟩

theorem matching_path (mat : IsMatching G M) (mf : f ∈ M) (fa : Same f s a) :
    ∃ T, Path G.adj s a T ∧ T.e f ∧ ∀ v, T.v v → v=f.1 ∨ v=f.2 := by
  have adj : G.adj s a := by
    have e := mat.1 _ mf
    rcases fa with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at e; exact e
    rw [l,r] at e; exact G.sym e
  have dis : Apart (point s).v (point a).v := by
    intro i hi hj
    have eq := (show i=s from hi).symm.trans (show i=a from hj)
    exact G.ir a (eq ▸ adj)
  refine ⟨_,(Path.one s).join (.one a) adj dis,.inr (.inr fa),?_⟩
  intro v hv
  change v=s ∨ v=a at hv
  rcases fa with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]; exact hv
  rw [l,r]; exact hv.symm

theorem avoid_other (mat : IsMatching G M) (mf : f ∈ M) (mg : g ∈ M) (ne : g ≠ f)
    (sub : ∀ v, P.v v → v=f.1 ∨ v=f.2) : ¬ P.v g.1 ∧ ¬ P.v g.2 := by
  obtain ⟨l,r,u,w⟩ := disjoint_matching mat mf mg ne
  exact ⟨fun m => (sub _ m).elim l r,fun m => (sub _ m).elim u w⟩

/-- Two omitted edges and the intervening cross edge give the entire outside path. -/
theorem pair_path (mat : IsMatching G M) (mf : f ∈ M) (mg : g ∈ M) (ne : g ≠ f)
    (fa : Same f s a) (gb : Same g b t) (cross : G.adj a b)
    (zf : Z f.1 ∧ Z f.2) (zg : Z g.1 ∧ Z g.2) :
    ∃ T, Path G.adj s t T ∧ T.e f ∧ T.e g ∧ (∀ v, T.v v → Z v) ∧ Good M T := by
  obtain ⟨U,u,uf,l⟩ := matching_path mat mf fa
  obtain ⟨W,w,wg,r⟩ := matching_path mat mg gb
  have dis : Apart U.v W.v := by
    intro i hi hj
    have d := avoid_other mat mf mg ne l
    rcases r i hj with eq|eq
    · exact d.1 (eq ▸ hi)
    exact d.2 (eq ▸ hi)
  refine ⟨_,u.join w cross dis,.inl uf,.inr (.inl wg),?_,?_⟩
  · intro i hi
    rcases (show U.v i ∨ W.v i from hi) with m|m
    · rcases l _ m with eq|eq
      · exact eq.symm ▸ zf.1
      exact eq.symm ▸ zf.2
    rcases r _ m with eq|eq
    · exact eq.symm ▸ zg.1
    exact eq.symm ▸ zg.2
  intro i mi
  by_cases e : i=f
  · subst i; exact .inl (.inl uf)
  by_cases d : i=g
  · subst i; exact .inl (.inr (.inl wg))
  have k := avoid_other mat mf mi e l
  have j := avoid_other mat mg mi d r
  exact .inr ⟨fun m => Or.elim m k.1 j.1,fun m => Or.elim m k.2 j.2⟩

structure Layout44 (G : Graph n) (M : Matching n) (C : Trace n) where
  Z : Region n
  s : V n
  t : V n
  a : V n
  b : V n
  x : V n
  y : V n
  A : Side44 G M Z s
  B : Side44 G M Z t
  ab : Across44 A B
  ba : Across44 B A
  dis : ∀ v ∈ A.X, v ∉ B.X
  fx : x ∈ A.F
  fy : y ∈ B.F
  ne : x ≠ y
  f : Edge n
  g : Edge n
  e : Edge n
  mf : f ∈ M
  mg : g ∈ M
  me : e ∈ M
  fg : g ≠ f
  fa : Same f s a
  gb : Same g b t
  cross : G.adj a b
  zf : Z f.1 ∧ Z f.2
  zg : Z g.1 ∧ Z g.2
  off : Apart C.v Z
  ce : C.e e
  P : Trace n
  p : Path G.adj y x P
  sub : ∀ i, P.v i → C.v i
  skip : ¬ P.v e.1 ∧ ¬ P.v e.2
  keep : ∀ i ∈ M, i ≠ e → C.e i → P.e i

theorem no_layout_positive (h : Hyp G M) (mx : Maximal G M) (cyc : Cycle G.adj C) (goodC : Good M C)
    (best : ∀ D, Cycle G.adj D → Good M D → score D M ≤ score C M) (L : Layout44 G M C) : False := by
  obtain ⟨u,v,Q,q,uv,su,tv,sep,sub,k⟩ := move_twice L.A L.B h mx L.p L.ne
    (fun i m => L.off i (L.sub i m)) L.fx L.fy L.ab L.ba L.dis
  obtain ⟨T,r,rf,rg,z,good⟩ := pair_path h.mat L.mf L.mg L.fg L.fa L.gb L.cross L.zf L.zg
  have dis : Apart Q.v T.v := fun i m j => sep i m (z i j)
  let D := close (glue Q T u L.s) v L.t
  have cy : Cycle G.adj D := by
    refine ⟨_,_,_,q.join r (G.sym su) dis,tv,?_,rfl⟩
    have := q.size_two uv.symm
    have := r.size_pos
    simp only [glue]; omega
  have carry : ∀ i ∈ M, i ≠ L.e → C.e i → D.e i :=
    fun i m d c => .inl (.inl (k i m (L.keep i m d c)))
  have gd : Good M D := by
    intro i mi
    rcases good i mi with l|l
    · exact .inl (.inl (.inr (.inl l)))
    have absent : (¬ L.P.v i.1 ∧ ¬ L.P.v i.2) ∨ D.e i := by
      by_cases d : i=L.e
      · subst i; exact .inl L.skip
      rcases goodC i mi with c|c
      · exact .inr (carry i mi d c)
      exact .inl ⟨fun m => c.1 (L.sub _ m),fun m => c.2 (L.sub _ m)⟩
    rcases absent with j|j
    · exact .inr ⟨fun m => Or.elim m (fun p => j.1 ((sub i mi).1 p)) l.1,
        fun m => Or.elim m (fun p => j.2 ((sub i mi).2 p)) l.2⟩
    exact .inl j
  have gt := gain_one (D:=D) (matching_nd h.mat) L.me L.ce L.mf L.mg L.fg
    (fun m => L.off _ (cyc.inc m).1 L.zf.1) (fun m => L.off _ (cyc.inc m).1 L.zg.1)
    (.inl (.inr (.inl rf))) (.inl (.inr (.inl rg))) carry
  exact Nat.not_lt_of_ge (best D cy gd) gt

theorem no_layout44 (h : Hyp G M) (mx : Maximal G M) (best : Best G M C) (L : Layout44 G M C) : False :=
  no_layout_positive h mx best.1 best.2.1 best.2.2.2 L
end LW
