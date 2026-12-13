import LovaszWoodall.Retained
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n}
  {x y z a b : V n} {f : Edge n} {u : Choice G M}

theorem path_chain (p : Path G.adj x y P) (q : Path G.adj y z Q) :
    ∃ T, Path G.adj x z T := by
  apply propagate (fun v => ∃ T, Path G.adj x v T) _ q ⟨_,p⟩
  intro i j e m
  obtain ⟨T,t⟩ := m
  by_cases h : T.v j
  · obtain ⟨_,_,r,_⟩ := fork t h
    exact ⟨_,r⟩
  exact ⟨_,t.join (.one j) e (fun v hv eq => h ((show v=j from eq) ▸ hv))⟩

theorem segment_chain (cy : Cycle G.adj C) (l : OnSegment G M C x a)
    (r : OnSegment G M C x b) : OnSegment G M C a b := by
  let D : Graph n := {
    adj := fun i j => Minus G M i j ∧ C.e (i,j)
    sym := fun h => ⟨⟨G.sym h.1.1,fun e m o => h.1.2 _ m (flip.mp o)⟩,reverse_cycle cy h.2⟩
    ir := fun i h => G.ir i h.1.1 }
  obtain ⟨_,ha,_,p⟩ := l
  obtain ⟨_,hb,_,q⟩ := r
  exact ⟨ha,hb,path_chain (G:=D) (reversePath (G:=D) p) q⟩

theorem separated45 (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (best : Best G M C) (mf : f ∈ M) (o : Omits G M f C) (no : ¬ Shared G f) :
    Apart (fun i => Attach G M C i f.1) (fun i => Attach G M C i f.2) := by
  rintro i ⟨a,l,fa⟩ ⟨b,r,fb⟩
  have ne : b ≠ a := fun eq => no ⟨_,fa,eq ▸ fb⟩
  have hit : ∃ g ∈ M, C.e g := by
    apply Classical.byContradiction
    intro nh
    have sm := only_one (f:=f) (C:=C) (matching_nd h.mat)
      (fun i mi hi => (nh ⟨i,mi,hi⟩).elim)
    have := best.2.2.1
    omega
  obtain ⟨g,mg,cg⟩ := hit
  obtain ⟨R,t,sub,keep⟩ := complement_segment best.1 cg mg (segment_chain best.1 l r) ne
  obtain ⟨T,p,pf,v⟩ := matching_path h.mat mf (show Same f f.1 f.2 from .inl ⟨rfl,rfl⟩)
  have off := (o.2.1 f mf).resolve_left o.2.2.1
  have dis : Apart R.v T.v := by
    intro z m j
    rcases v z j with eq|eq
    · exact off.1 (eq ▸ sub z m)
    exact off.2 (eq ▸ sub z m)
  apply mx.1
  refine ⟨_,⟨_,_,_,t.join p (G.sym fa) dis,fb,?_,rfl⟩,?_⟩
  · have := t.size_two ne
    have := p.size_pos
    simp only [glue]; omega
  intro j mj
  by_cases c : C.e j
  · exact .inl (.inl (keep _ mj c))
  exact .inl (.inr (.inl ((o.2.2.2 _ mj c).symm ▸ pf)))

structure Border45 (G : Graph n) (M : Matching n) (s t : V n) where
  X : List (V n)
  F : List (V n)
  nd : X.Nodup
  away : ∀ i ∈ M, i.1 ∉ X ∧ i.2 ∉ X
  dis : ∀ z ∈ F, z ∉ X
  sf : s ∉ F
  loc : ∀ w ∈ X, ∀ v, G.adj w v → v=s ∨ v ∈ F ∨ v ∈ X
  near : ∀ v, G.adj s v → v ∈ X ∨ v ∈ F ∨ v=t
  outside : ∃ z, z ≠ s ∧ z ≠ t ∧ z ∉ X ∧ z ∉ F

theorem Border45.adj (A : Border45 G M a b) (h : Hyp G M) (mx : Maximal G M)
    (na : a ∉ A.X) (size : A.F.length+1 ≤ M.length) :
    (∀ w ∈ A.X, ∀ v ∈ A.F, G.adj w v) ∧ (∀ w ∈ A.X, G.adj a w) := by
  have c := Fan.complete_to (U:=[a]) (F:=A.F) h mx (by simp; omega) A.away
    (by simpa using na) A.dis (by simpa using A.loc)
  exact ⟨fun i m j d => c i m j (.inr d),fun i m => G.sym (c i m a (.inl (by simp)))⟩

theorem Border45.cut (A : Border45 G M a b) (ne : a ≠ b) : Nonempty (Frontier G (A.F.length+1)) := by
  obtain ⟨z,za,zb,zx,zf⟩ := A.outside
  refine ⟨⟨fun v => v=a ∨ v ∈ A.X,a,z,b::A.F,Nat.le_refl _,.inl rfl,
    fun m => m.elim za zx,by simp [ne,A.sf],by simp [zb,zf],?_⟩⟩
  intro i j hi e hj
  have nb : j ≠ b := fun eq => hj (by simp [eq])
  have nf : j ∉ A.F := fun m => hj (List.mem_cons_of_mem _ m)
  rcases hi with rfl|m
  · exact .inr ((A.near j e).resolve_right (fun l => l.elim nf nb))
  exact (A.loc _ m j e).imp_right (fun l => l.resolve_left nf)

def Twin (G : Graph n) (M : Matching n) (C : Trace n) (F : List (V n)) (v : V n) :=
  ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ OnSegment G M C v i ∧ OnSegment G M C v j

/-- R and B list the pairs of segment ends. The number of single-mark
segments is S. Neither equality of the counts nor adjacency to F is assumed. -/
structure Borders45 (G : Graph n) (M : Matching n) (C : Trace n) (f : Edge n) where
  bridge : IsBridge G C f
  A : Border45 G M f.1 f.2
  D : Border45 G M f.2 f.1
  R : Matching n
  B : Matching n
  S : Nat
  total : R.length+B.length+S = score C M
  l : A.F.length ≤ 2*R.length+S
  r : D.F.length ≤ 2*B.length+S
  singleton : 0 < S → ∃ v ∈ A.F, v ∈ D.F
  partition : S=0 → (usedEnds f M).Perm (pairsEnds R ++ pairsEnds B)
  red : ∀ i ∈ R, Twin G M C A.F i.1 ∧ Twin G M C A.F i.2
  blue : ∀ i ∈ B, Twin G M C D.F i.1 ∧ Twin G M C D.F i.2
  all : S=0 → ∀ v, C.v v → Twin G M C A.F v ∨ Twin G M C D.F v

theorem Borders45.count (L : Borders45 G M C f) (h : Hyp G M) (mx : Maximal G M)
    (mf : f ∈ M) (one : score C M + 1 = M.length) (no : ¬ Shared G f) :
    L.S=0 ∧ L.R.length=L.B.length ∧
    (∀ i ∈ L.A.F, G.adj f.1 i) ∧ (∀ i ∈ L.D.F, G.adj f.2 i) := by
  have ne : f.1 ≠ f.2 := fun eq => G.ir f.2 (eq ▸ h.mat.1 _ mf)
  obtain ⟨p⟩ := L.A.cut ne
  obtain ⟨q⟩ := L.D.cut ne.symm
  have := frontier_bound h.conn p
  have := frontier_bound h.conn q
  have := L.total
  have := L.l
  have := L.r
  obtain ⟨ac,asx⟩ := L.A.adj h mx (L.A.away _ mf).1 (by omega)
  obtain ⟨dc,dsx⟩ := L.D.adj h mx (L.D.away _ mf).2 (by omega)
  have l := frontier_complete h mx mf (s:=f.1) (y:=f.2) (.inl ⟨rfl,rfl⟩)
    (F:=L.A.F) (by omega) L.A.nd L.A.away L.A.dis L.A.sf ac asx L.A.loc L.A.near
  have r := frontier_complete h mx mf (s:=f.2) (y:=f.1) (.inr ⟨rfl,rfl⟩)
    (F:=L.D.F) (by omega) L.D.nd L.D.away L.D.dis L.D.sf dc dsx L.D.loc L.D.near
  refine ⟨?_,by omega,l,r⟩
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨v,a,b⟩ := L.singleton pos
  exact no ⟨_,l v a,r v b⟩

theorem twin_adj {F : List (V n)} (adj : ∀ i ∈ F, G.adj a i) (m : Twin G M C F x) :
    TwoAttachments G M C x a ∧ Attach G M C x a := by
  obtain ⟨i,hi,j,hj,ne,l,r⟩ := m
  exact ⟨⟨_,_,ne,l,r,adj _ hi,adj _ hj⟩,⟨_,l,adj _ hi⟩⟩

theorem Borders45.segments (L : Borders45 G M C f) (h : Hyp G M) (k : 3 ≤ M.length)
    (mx : Maximal G M) (best : Best G M C) (mf : f ∈ M) (o : Omits G M f C)
    (no : ¬ Shared G f) : Segments G M C f := by
  have one := one_missing_score (matching_nd h.mat) mf o.2.2.1
    (fun i m d => Classical.byContradiction (fun n => d (o.2.2.2 i m n)))
  obtain ⟨z,eq,l,r⟩ := L.count h mx mf one no
  have tot := L.total
  have pr : 0 < L.R.length := by omega
  have pb : 0 < L.B.length := by omega
  have sep := separated45 h k mx best mf o no
  refine ⟨.inl L.bridge,fun _ => ⟨⟨L.R.length,L.B.length,0,by omega,pr,by omega,
    by omega,fun h => by omega⟩⟩,⟨?_,?_⟩,?_⟩
  · obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pr
    exact ⟨_,(twin_adj l (L.red i m).1).2⟩
  · obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pb
    exact ⟨_,(twin_adj r (L.blue i m).1).2⟩
  intro _ v hv
  rcases L.all z v hv with m|m
  · obtain ⟨t,a⟩ := twin_adj l m
    exact ⟨.inl a,fun i j => (sep v i j).elim,fun _ => .inl t,fun j => (sep v a j).elim⟩
  obtain ⟨t,a⟩ := twin_adj r m
  exact ⟨.inr a,fun i j => (sep v i j).elim,fun i => (sep v i a).elim,fun _ => .inl t⟩

theorem border_balance (L : Borders45 G M u.cyc u.edge) (h : Hyp G M)
    (mx : Maximal G M) (no : ¬ Shared G u.edge) : EqualEnds u := by
  obtain ⟨z,_,l,r⟩ := L.count h mx u.inside u.single no
  let t : Inventory u := {
    R := L.R
    B := L.B
    partition := L.partition z
    red := fun i m => ⟨(u.pr.redSeg _).mpr (twin_adj l (L.red i m).1).2,
      (u.pr.redSeg _).mpr (twin_adj l (L.red i m).2).2⟩
    blue := fun i m => ⟨(u.pr.blueSeg _).mpr (twin_adj r (L.blue i m).1).2,
      (u.pr.blueSeg _).mpr (twin_adj r (L.blue i m).2).2⟩
    total := by have := L.total; omega }
  have ne : u.edge.1 ≠ u.edge.2 := by
    have a := h.mat.1 _ u.inside
    intro eq; rw [eq] at a; exact G.ir _ a
  obtain ⟨p⟩ := L.A.cut ne
  obtain ⟨q⟩ := L.D.cut ne.symm
  have := L.l
  have := L.r
  exact ends_of_frontiers h t {p with small := by change _ ≤ 2*L.R.length+1; have := p.small; omega}
    {q with small := by change _ ≤ 2*L.B.length+1; have := q.small; omega}
end LW
