import LovaszWoodall.Terminals46
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b x y z i j : V n} {f g : Edge n} {H K : Region n}

theorem ring_from_split (ph : Apart P.v H) (pk : Apart P.v K)
    (hk : Apart H K) (cover : ∀ e ∈ M, P.e e ∨ e=f ∨ e=g)
    (l : Path G.adj i x U) (r : Path G.adj y j W) (lr : Apart U.v W.v)
    (sub : ∀ v, U.v v ∨ W.v v → P.v v)
    (keep : ∀ e ∈ M, P.e e → U.e e ∨ W.e e)
    (left : Access46 G H f x j) (right : Access46 G K g y i) : Nonempty (Ring G M) := by
  obtain ⟨c,d,T,t,ht,tf,xc,dj⟩ := left
  obtain ⟨u,v,S,s,ks,sg,yu,vi⟩ := right
  refine ⟨⟨i,x,c,d,j,y,u,v,U,T,W,S,l,t,reversePath r,s,
    fun w m h => ph w (sub _ (.inl m)) (ht _ h),lr,
    fun w m h => pk w (sub _ (.inl m)) (ks _ h),
    fun w h m => ph w (sub _ (.inr m)) (ht _ h),
    fun w h m => hk w (ht _ h) (ks _ m),
    fun w m h => pk w (sub _ (.inr m)) (ks _ h),xc,dj,yu,vi,?_⟩⟩
  intro e me
  rcases cover _ me with m|rfl|rfl
  · exact (keep _ me m).imp_right (fun h => .inr (.inl h))
  · exact .inr (.inl tf)
  exact .inr (.inr (.inr (.inl sg)))

theorem flexible_ring (p : Path G.adj a b P) (ph : Apart P.v H) (pk : Apart P.v K)
    (hk : Apart H K) (cover : ∀ e ∈ M, P.e e ∨ e=f ∨ e=g)
    (q : Path (AlongFree M P) x y Q) (ne : x ≠ y)
    (l : ∀ i, i=a ∨ i=b → Access46 G H f x i)
    (r : ∀ i, i=a ∨ i=b → Access46 G H f y i)
    (o : z=a ∨ z=b) (u : Access46 G K g x z) (v : Access46 G K g y z) :
    Nonempty (Ring G M) := by
  obtain ⟨i,j,L,R,ord,t,s,d,sub,keep⟩ := split_marks p q ne
  have hi := ord.elim (fun m => Or.inl (b:=i=b) m.1) (fun m => .inr m.1)
  have hj := ord.elim (fun m => Or.inr (a:=j=a) m.2) (fun m => .inl m.2)
  have h : z=i ∨ z=j := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact o
    exact o.symm
  rcases h with e|e
  · subst z
    exact ring_from_split ph pk hk cover t s d sub keep (l _ hj) v
  subst z
  exact ring_from_split ph pk hk cover (reversePath s) (reversePath t) d.symm
    (fun _ h => sub _ h.symm) (fun _ m e => (keep _ m e).symm) (r _ hi) u

namespace Block.Scene
open HopOne Classical
variable {S : Scene n} {d : Strip S g x y}

theorem Swap.impossible (r : Swap d a b) (h : Rigid S) : False := by
  obtain ⟨c,dc,ca,cb⟩ := another h.many a b
  obtain ⟨i,_,_,m,_⟩ := twin_away (r.sub _ r.q.ends.1) (r.sub _ r.q.ends.2) dc ca cb
    (init ⟨d.sub _ d.p.ends.1,S.G.sym r.xa |> Or.inl⟩)
    (init ⟨d.sub _ d.p.ends.2,.inl r.by'⟩)
  have v := r.back m
  obtain ⟨l,k⟩ := r.ends h.min
  have ne : d.l.w ≠ d.r.w := fun e => d.dis _ d.l.p.ends.2
    (Eq.mp (congrArg d.r.U.v e.symm) d.r.p.ends.2)
  have ax : S.G.adj d.l.w x := cy_adj S.o.1 d.l.link
  have by' : S.G.adj d.r.w y := cy_adj S.o.1 d.r.link
  have no : ¬ r.scene.Has i := by
    rintro ⟨j,s,w⟩
    have t := v.move s
    apply r.exclude h t
    rintro z (rfl|rfl)
    · obtain ⟨_,p,u,e⟩ := r.core.1.join _ _ k l ne.symm
      exact ⟨_,_,_,p,u,e,S.G.sym (w.2 _ k),ax⟩
    obtain ⟨_,p,u,e⟩ := r.core.1.join _ _ l k ne
    exact ⟨_,_,_,p,u,e,S.G.sym (w.2 _ l),by'⟩
  obtain ⟨t,j,z,dt,n,p,q,s,u⟩ := double_at v.1 no
  have mj := v.move s
  have mz := v.move u
  have seg := segment_chain r.om.1 s u
  obtain ⟨_,path⟩ := (mj.transport r.covered d.p (fun _ e => .inl (.inl e))
    S.o.1 d.sub d.edge (.inr seg)).2.2
  have pair : ∃ w, (w=x ∨ w=y) ∧ Access46 S.G r.E g j w ∧ Access46 S.G r.E g z w := by
    by_cases e : t=d.l.w
    · have o : t ≠ d.r.w := e.symm ▸ ne
      exact ⟨_,.inr rfl,access_of dt k o p by',access_of dt k o q by'⟩
    exact ⟨_,.inl rfl,access_of dt l e p ax,access_of dt l e q ax⟩
  obtain ⟨_,ord,l',k'⟩ := pair
  obtain ⟨R⟩ := flexible_ring d.p r.common_path.1 r.common_path.2.1 r.disjoint
    r.common_path.2.2 path n (r.access h mj) (r.access h mz) ord l' k'
  exact S.mx.1 (ring_cycle R)

theorem Rigid.absurd (h : Rigid S) : False := by
  obtain ⟨g,m,e⟩ := S.hit
  obtain ⟨x,a,nx,sx,da,ax⟩ := port (S.o.1.inc e).1 (no_common h.min _)
  obtain ⟨y,b,ny,sy,db,by'⟩ := port (S.o.1.inc e).2 (no_common h.min _)
  obtain ⟨d⟩ := strip m e sx sy nx ny
  obtain ⟨r⟩ := d.swap da db (h.distinct m e sx sy da ax by') ax by'
  exact r.impossible h

theorem no_shared (min : FixedMin S.G S.M S.f S.C) : ¬ Shared S.G S.f := by
  by_cases many : 3 ≤ (enum S.D).length
  · exact (Rigid.absurd ⟨min,many⟩).elim
  have := S.two
  exact no_shared_two min (by omega)
end Block.Scene

theorem short_verified : ShortComparison46 := by
  intro n G M C f h k mx b m o min _ sh
  obtain ⟨l,r⟩ := (o.2.1 f m).resolve_left o.2.2.1
  obtain ⟨D,d⟩ := Block.maximal (h.mat.1 _ m) l r
  exact (Block.Scene.no_shared (S:=⟨G,M,C,f,D,h,k,mx,b,m,o,d⟩) min sh).elim

theorem bridge_verified : BridgeProfile := bridge_v4 structure_verified short_verified

theorem main_after_short (red : RemainingReduction) : Thm13 := main_reduced red short_verified
theorem result_after_short (kawa : Kawarabayashi) (red : RemainingReduction) : LovaszWoodall :=
  result_reduced kawa red short_verified
#print axioms short_verified
#print axioms result_after_short
end LW
