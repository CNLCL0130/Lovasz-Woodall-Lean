import LovaszWoodall.Lift
namespace LW.Multi.Net
open Block Classical
variable {n : Nat} {H : Net n} {a b c d i j x y z u v : V n} {P Q : Trace n}
  {U A B R : Region n} {f g : Edge n}

structure Channel (H : Net n) (x a : V n) (U : Region n) : Prop where
  both : ∀ i, U i → H.Touch i x ∧ H.Touch i a
  closed : ∀ i j, U i → H.Out j → H.G.adj i j → U j
  reach : Arm H.G U x a

theorem Channel.contain (l : H.Channel x a U) (m : U i) (p : Path H.dead.adj i j P) :
    ∀ z, P.v z → U z := by
  intro z v
  obtain ⟨_,_,t,_,_⟩ := fork p v
  exact propagate (G:=H.dead) U (fun _ _ e h => l.closed _ _ h e.2.2 e.1) t m

theorem Channel.access (l : H.Channel x a U) (m : U i) (e : H.G.adj i j) : Arm H.G U x j := by
  obtain ⟨_,_,_,p,k⟩ := (l.both _ m).1
  exact .via (H.G.sym k) ((reversePath p).mono (fun _ _ h => h.1)) e (l.contain m p)

theorem channel (l : H.Jump x a) : H.Channel x a (fun i => H.Touch i x ∧ H.Touch i a) :=
  ⟨fun _ v => v,fun _ _ m o e => ⟨touch_extend m.1 o (H.G.sym e),touch_extend m.2 o (H.G.sym e)⟩,branch l⟩

theorem direct (e : H.G.adj x a) : H.Channel x a (fun _ => False) :=
  ⟨fun _ h => h.elim,fun _ _ m => m.elim,.direct e⟩

def component (H : Net n) (z i : V n) := H.Out i ∧ ∃ P, Path H.dead.adj z i P

theorem follows (m : H.component z i) (t : H.Touch z x) : H.Touch i x := by
  obtain ⟨o,_,p⟩ := m
  obtain ⟨_,_,_,q,e⟩ := t
  obtain ⟨_,k⟩ := path_chain (reversePath p) q
  exact ⟨o,_,_,k,e⟩

theorem extend_component (m : H.component z i) (o : H.Out j) (e : H.G.adj i j) :
    H.component z j := by
  obtain ⟨h,_,p⟩ := m
  have t : H.dead.adj i j := ⟨e,h,o⟩
  have d : Apart (point i).v (point j).v :=
    fun _ a b => H.dead.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
  exact ⟨o,path_chain p ((Path.one _).join (.one _) t d)⟩

theorem via (l : H.Touch z x) (r : H.Touch z a) : H.Channel x a (H.component z) := by
  refine ⟨fun _ m => ⟨follows m l,follows m r⟩,fun _ _ => extend_component,?_⟩
  obtain ⟨o,i,_,p,e⟩ := l
  obtain ⟨_,j,_,q,k⟩ := r
  obtain ⟨_,t⟩ := path_chain (reversePath p) q
  refine .via (H.G.sym e) (t.mono (fun _ _ h => h.1)) k ?_
  intro v m
  obtain ⟨_,_,u,_,_⟩ := fork t m
  obtain ⟨_,s⟩ := path_chain p u
  exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _ => h.2.2) s o,_,s⟩

theorem lift_channels (h : H.pool.Alt a b A) (l : H.Channel x a U) (r : H.Channel y b R)
    (off : Apart U R) :
    ∃ i j T, Path H.G.adj i j T ∧ H.G.adj x i ∧ H.G.adj j y ∧ Good H.N T ∧
      (∀ z, T.v z → H.whole A z) ∧ ∃ f ∈ H.N, T.e f := by
  obtain ⟨P,p,g,s⟩ := lift_alt h
  have zb := node.mp (Pool.adj_node ⟨_,h⟩)
  have za := node.mp (Pool.adj_node ⟨_,h.rev⟩)
  obtain ⟨i,Q,xi,q,k,t,start,_⟩ := extend_good p g (fun v => edge_out zb (l.both _ v).1.1)
    (fun _ m => H.free _ (l.both _ m).1.1) l.reach (fun _ _ => l.access)
  have sub : ∀ z, Q.v z → H.whole A z := fun z m =>
    (t _ m).elim (s _) (fun d => .inr ⟨_,h.ends.1,(l.both _ d).2⟩)
  have out : ∀ z, Q.v z → ¬ H.Z z → H.Out z := by
    intro z m n
    rcases sub z m with j|⟨_,_,u⟩
    · obtain ⟨_,e,_⟩ := h.mate j; exact (n (dz e)).elim
    exact u.1
  have no : ¬ R i := by
    intro m
    have o := (r.both _ m).1.1
    rcases start with eq|u|⟨z,w,e⟩
    · exact edge_out za (eq ▸ o)
    · exact off _ u m
    exact off _ (l.closed _ _ w o e) m
  obtain ⟨j,T,yj,rev,good,inc,_,rest⟩ := extend_good (reversePath q) k no
    (fun _ m => H.free _ (r.both _ m).1.1) r.reach (fun _ _ => r.access)
  refine ⟨_,_,_,reversePath rev,xi,H.G.sym yj,good,fun _ m =>
    (inc _ m).elim (sub _) (fun d => .inr ⟨_,h.ends.2.1,(r.both _ d).2⟩),?_⟩
  apply Classical.byContradiction
  intro none
  have nz : ∀ z, T.v z → ¬ H.Z z := by
    rintro z m ⟨f,l,d⟩
    have e := (good f l).resolve_left (fun t => none ⟨_,l,t⟩)
    exact d.elim (fun h => e.1 (h ▸ m)) (fun h => e.2 (h ▸ m))
  have outT : ∀ z, T.v z → H.Out z := fun z m =>
    (inc _ m).elim (fun v => out _ v (nz _ m)) (fun w => (r.both _ w).1.1)
  rcases rest with m|⟨u,v,W,tb,e,w,d⟩
  · exact nz _ (m _ q.ends.2) zb
  exact no (Block.Scene.carry (A:=T.v) (B:=R) w d
    (r.closed _ _ tb (outT _ (d _ w.ends.1)) e)
    (fun _ _ _ m adj h => r.closed _ _ h (outT _ m) adj))
end LW.Multi.Net
