import LovaszWoodall.Middle46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v i j : V n}
  {d : Strip S g x y}

structure Rigid (S : Scene n) : Prop where
  min : FixedMin S.G S.M S.f S.C
  many : 3 ≤ (enum S.D).length

theorem Rigid.rim (h : Rigid S) (da : S.D a) (cx : S.C.v x) (ax : S.G.adj a x) :
    S.rim a x := by
  obtain ⟨_,_,t⟩ := select_tight S
  exact ⟨init ⟨cx,.inl ax⟩,fun k => t.empty h.many da (x:=x) (.inr (.inl k))⟩

theorem Rigid.two (h : Rigid S) (da : S.D a) :
    ∃ i j, i ≠ j ∧ S.rim a i ∧ S.rim a j ∧ OnSegment S.G S.M S.C i j ∧
      ∀ z, S.rim a z → z=i ∨ z=j := by
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  have k : T.common=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    exact no_common h.min i ⟨T.valid _ m,fun b db =>
      t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr m))))⟩
  have size := T.size
  rw [k,List.length_nil] at size
  have := h.many
  have c := t.count.resolve_left (by omega)
  obtain ⟨r,_,i,j,n,vi,vj,p,q⟩ := T.occurrence _ (t.names _ da)
  have z := t.size _ da
  have w := perm_of_inclusion (L:=[i,j]) (R:=enum (S.rim a)) (by simp [n])
    (by simp [p,q]) (by simp only [List.length_cons,List.length_nil]; omega)
  exact ⟨_,_,n,p,q,r.seg S.o.1 vi vj,fun _ m => by simpa using w.mem_iff.mpr (mem.mpr m)⟩

theorem Rigid.same (h : Rigid S) (da : S.D a) (l : S.rim a x) (k : S.rim a y) :
    OnSegment S.G S.M S.C x y := by
  obtain ⟨i,j,_,_,_,s,t⟩ := h.two da
  rcases t _ l with rfl|rfl <;> rcases t _ k with eq|eq <;> subst_vars
  all_goals first | exact s | exact seg_sym S.o.1 s | exact segment_self (marked l.1)

theorem Rigid.distinct (h : Rigid S) (mg : g ∈ S.M) (e : S.C.e g)
    (l : OnSegment S.G S.M S.C g.1 x) (r : OnSegment S.G S.M S.C g.2 y)
    (da : S.D a) (ax : S.G.adj a x) (by' : S.G.adj b y) : a ≠ b := by
  intro eq; subst b
  have s := h.same da (h.rim da l.2.1 ax) (h.rim da r.2.1 by')
  have seg := segment_chain S.o.1 (segment_chain S.o.1 s (seg_sym S.o.1 l))
    (seg_sym S.o.1 r)
  obtain ⟨P,p,eq⟩ := openEdge S.o.1 e
  have w := segWalk seg eq mg
  have le : score S.C S.M ≤ 1 := by
    apply only_one (f:=g) (matching_nd S.h.mat)
    intro i m t
    rw [eq] at t
    exact same_mat S.h.mat mg m (Or.resolve_left t (fun u => barrier p m u w))
  have := S.one; have := S.k; omega

theorem double_at (m : S.C.v x) (no : ¬ S.Has x) :
    ∃ a i j, S.D a ∧ i ≠ j ∧ S.rim a i ∧ S.rim a j ∧
      OnSegment S.G S.M S.C x i ∧ OnSegment S.G S.M S.C x j := by
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  obtain ⟨r,h,v⟩ := all _ m
  by_cases z : Big S r
  · obtain ⟨a,d,i,j,ne,l,k,p,q⟩ := z
    exact ⟨_,_,_,d,ne,p,q,r.seg S.o.1 v l,r.seg S.o.1 v k⟩
  obtain ⟨i,u,w⟩ := T.single _ h z
  exact (no ⟨i,r.seg S.o.1 v w,T.valid _ u,fun b db =>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr u))))⟩).elim

theorem Rigid.double_at (h : Rigid S) (m : S.C.v x) :
    ∃ a i j, S.D a ∧ i ≠ j ∧ S.rim a i ∧ S.rim a j ∧
      OnSegment S.G S.M S.C x i ∧ OnSegment S.G S.M S.C x j :=
  Scene.double_at m (fun ⟨_,_,k⟩ => no_common h.min _ k)

theorem Swap.exclude (r : Swap d a b) (h : Rigid S) (m : r.scene.Middle x y i)
    (z : ∀ j, j=x ∨ j=y → Access46 S.G r.E g i j) : False := by
  have old := r.middle m
  obtain ⟨c,l,k,dc,ne,p,q,u,v⟩ := h.double_at old.1
  have ca : c ≠ a := by
    intro e; subst c
    exact old.2.1 (segment_chain S.o.1 (seg_sym S.o.1 u)
      (h.same dc p (h.rim dc (d.sub _ d.p.ends.1) (S.G.sym r.xa))))
  have cb : c ≠ b := by
    intro e; subst c
    exact old.2.2 (segment_chain S.o.1 (seg_sym S.o.1 u)
      (h.same dc p (h.rim dc (d.sub _ d.p.ends.2) r.by')))
  have aux : ∀ j, S.rim c j → OnSegment S.G S.M S.C i j → i=j := by
    intro j mj s
    apply Classical.byContradiction
    intro n
    obtain ⟨_,t⟩ := (old.transport d.covered d.p d.edge r.om.1 (fun _ v => .inl v)
      (fun _ e => .inl (.inl e)) (.inr s)).2.2
    obtain ⟨R⟩ := retained_ring d.p r.common_path.2.1 r.common_path.1 r.disjoint.symm
      (fun _ t => (r.common_path.2.2 _ t).imp_right Or.symm) t n z (by
        rintro j (rfl|rfl)
        · exact access_of dc (r.sub _ r.q.ends.1) ca mj (S.G.sym r.xa)
        exact access_of dc (r.sub _ r.q.ends.2) cb mj r.by')
    exact S.mx.1 (ring_cycle R)
  exact ne ((aux _ p u).symm.trans (aux _ q v))

theorem another (h : 3 ≤ (enum S.D).length) (a b : V n) :
    ∃ c, S.D c ∧ c ≠ a ∧ c ≠ b := by
  apply Classical.byContradiction
  intro no
  have t := length_le (nd S.D) (R:=[a,b]) (by
    intro c m
    by_cases e : c=a
    · simp [e]
    have z : c=b := Classical.byContradiction (fun v => no ⟨_,mem.mp m,e,v⟩)
    simp [z])
  simp at t; omega

theorem twin_away (da : S.D a) (db : S.D b) (dc : S.D u) (ca : u ≠ a) (cb : u ≠ b)
    (ax : S.marks a x) (by' : S.marks b y) :
    ∃ i j, i ≠ j ∧ S.Middle x y i ∧ S.rim u i ∧ S.rim u j ∧ OnSegment S.G S.M S.C i j := by
  obtain ⟨_,T,t⟩ := select_tight S
  obtain ⟨r,_,i,j,ne,l,k,p,q⟩ := T.occurrence _ (t.names _ dc)
  have s := r.seg S.o.1 l k
  have aux : ∀ v w, S.D v → u ≠ v → S.marks v w → ¬ OnSegment S.G S.M S.C i w := by
    intro v w dv n m e
    have z := separate dc dv n
    exact ne ((z _ _ p.1 m e).trans (z _ _ q.1 m (segment_chain S.o.1 s e)).symm)
  exact ⟨_,_,ne,⟨marked p.1,aux _ _ da ca ax,aux _ _ db cb by'⟩,p,q,s⟩

theorem Swap.exact_ends (r : Swap d a b) (h : Rigid S) :
    g.1=d.l.w ∧ g.2=d.r.w := by
  obtain ⟨l,k⟩ := r.ends h.min
  have two : (enum r.scene.D).length=2 := by
    have := r.scene.two
    apply Classical.byContradiction
    intro no
    obtain ⟨c,dc,n,m⟩ := another (S:=r.scene) (by omega) d.l.w d.r.w
    have ax : r.scene.marks d.l.w x := init ⟨.inl d.p.ends.1,.inl (cy_adj S.o.1 d.l.link)⟩
    have by' : r.scene.marks d.r.w y := init ⟨.inl d.p.ends.2,.inl (cy_adj S.o.1 d.r.link)⟩
    obtain ⟨i,_,_,v,p,_,_⟩ := twin_away (S:=r.scene) l k dc n m ax by'
    apply r.exclude h v
    rintro z (rfl|rfl)
    · exact access_of (S:=r.scene) dc l n p (cy_adj S.o.1 d.l.link)
    exact access_of (S:=r.scene) dc k m p (cy_adj S.o.1 d.r.link)
  have pair := Tight.pair_of_two two
  exact ⟨((pair.2.2.2 _ l).resolve_right (fun e =>
    d.dis _ d.l.p.ends.2 (Eq.mp (congrArg d.r.U.v e.symm) d.r.p.ends.1))).symm,
    ((pair.2.2.2 _ k).resolve_left (fun e =>
      d.dis _ (Eq.mp (congrArg d.l.U.v e.symm) d.l.p.ends.1) d.r.p.ends.2)).symm⟩

theorem Rigid.force (h : Rigid S) (mg : g ∈ S.M) (e : S.C.e g)
    (sx : OnSegment S.G S.M S.C g.1 x) (sy : OnSegment S.G S.M S.C g.2 y)
    (nx : x ≠ g.1) (ny : y ≠ g.2) (da : S.D a) (db : S.D b)
    (ax : S.G.adj a x) (by' : S.G.adj b y) :
    Street S.M S.C (g.1,x) ∧ Street S.M S.C (g.2,y) := by
  obtain ⟨d⟩ := strip mg e sx sy nx ny
  obtain ⟨r⟩ := d.swap da db (h.distinct mg e sx sy da ax by') ax by'
  obtain ⟨l,k⟩ := r.exact_ends h
  rw [l,k]
  exact ⟨⟨d.l.link,d.l.free⟩,⟨d.r.link,d.r.free⟩⟩
end LW.Block.Scene
