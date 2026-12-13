import LovaszWoodall.Net
namespace LW.Multi.Net
open Block Classical
variable {n : Nat} {H : Net n} {a b c d i j x y z u v : V n} {P Q : Trace n}
  {U A B : Region n} {f g : Edge n}

theorem extend (p : Path H.G.adj a b P) (good : Good H.N P)
    (j : H.Jump x a) (nb : ¬ (H.Touch b x ∧ H.Touch b a)) :
    ∃ i T, H.G.adj x i ∧ Path H.G.adj i b T ∧ Good H.N T ∧
      (∀ j, T.v j → P.v j ∨ (H.Touch j x ∧ H.Touch j a)) ∧
      ((∀ j, P.v j → T.v j) ∨ ∃ u v W, (H.Touch u x ∧ H.Touch u a) ∧
        H.G.adj u v ∧ Path H.G.adj v b W ∧ ∀ j, W.v j → T.v j) :=
  by
    obtain ⟨_,_,e,q,g,s,_,r⟩ := extend_good p good nb (fun _ m => H.free _ m.1.1) (branch j) (fun _ _ => access)
    exact ⟨_,_,e,q,g,s,r⟩

theorem lift_alt (h : H.pool.Alt a b A) :
    ∃ P, Path H.G.adj a b P ∧ Good H.N P ∧ ∀ i, P.v i → H.whole A i := by
  induction h with
  | @one a b e =>
    obtain ⟨f,m,o⟩ := (show H.D a b from e)
    obtain ⟨_,p,k,s⟩ := matching_path H.mat m o
    refine ⟨_,p,?_,?_⟩
    · intro g l
      by_cases z : g=f
      · exact .inl (z.symm ▸ k)
      exact .inr (avoid_other H.mat m l z s)
    intro i v
    left
    have q := s _ v
    rcases o with ⟨u,w⟩|⟨u,w⟩ <;> rw [u,w] at q
    · exact q
    exact q.symm
  | @join a b c d L R p q j dis l r =>
    obtain ⟨U,u,g,s⟩ := l
    obtain ⟨W,w,k,t⟩ := r
    have za := node.mp (Pool.adj_node ⟨_,p.rev⟩)
    have zd := node.mp (Pool.adj_node ⟨_,q⟩)
    obtain ⟨i,V,z,v,m,h,_⟩ := extend (reversePath u) g (sym j) (fun n => edge_out za n.1.1)
    have loc : ∀ i, V.v i → H.whole L i := by
      intro i a
      exact (h _ a).elim (s _) (fun z => .inr ⟨_,p.ends.2.1,z.2⟩)
    have cross : ∀ i, V.v i → W.v i → ¬ H.Z i := by
      intro i x y n
      have no : ∀ D, ¬ H.fringe D i := fun _ ⟨_,_,r⟩ => edge_out n r.1
      exact dis _ ((loc _ x).resolve_right (no _)) ((t _ y).resolve_right (no _))
    have nd : ¬ V.v d := fun e => cross _ e w.ends.2 zd
    obtain ⟨_,o,h',inc⟩ := meet_good (reversePath v) w m k (H.G.sym z) cross nd
    refine ⟨_,o,h',?_⟩
    intro i mi
    rcases inc _ mi with x|x
    · rcases loc _ x with y|⟨_,y,f⟩
      · exact .inl (.inl y)
      exact .inr ⟨_,.inl y,f⟩
    rcases t _ x with y|⟨_,y,f⟩
    · exact .inl (.inr y)
    exact .inr ⟨_,.inr y,f⟩

theorem lift (h : H.pool.Alt a b A) (l : H.Jump x a) (r : H.Jump y b)
    (off : ¬ H.Jump x b) :
    ∃ i j T, Path H.G.adj i j T ∧ H.G.adj x i ∧ H.G.adj j y ∧ Good H.N T ∧
      (∀ z, T.v z → H.whole A z) ∧ ∃ f ∈ H.N, T.e f := by
  obtain ⟨P,p,g,s⟩ := lift_alt h
  have zb := node.mp (Pool.adj_node ⟨_,h⟩)
  obtain ⟨i,Q,xi,q,k,t,_⟩ := extend p g l (fun n => edge_out zb n.1.1)
  have sub : ∀ z, Q.v z → H.whole A z := fun z m =>
    (t _ m).elim (s _) (fun d => .inr ⟨_,h.ends.1,d.2⟩)
  have out : ∀ z, Q.v z → ¬ H.Z z → H.Out z := by
    intro z m n
    rcases sub z m with j|⟨_,_,u⟩
    · obtain ⟨_,e,_⟩ := h.mate j; exact (n (dz e)).elim
    exact u.1
  have ix : ∀ z, H.Out z → H.G.adj x z → H.Touch z x := fun _ o e => touch_near o (H.G.sym e)
  have no : ¬ (H.Touch i y ∧ H.Touch i b) :=
    fun w => off (.inr ⟨_,ix _ w.1.1 xi,w.2⟩)
  obtain ⟨j,T,yj,rev,good,inc,rest⟩ := extend (reversePath q) k r no
  refine ⟨_,_,_,reversePath rev,xi,H.G.sym yj,good,fun _ m =>
    (inc _ m).elim (sub _) (fun d => .inr ⟨_,h.ends.2.1,d.2⟩),?_⟩
  apply Classical.byContradiction
  intro none
  have nz : ∀ z, T.v z → ¬ H.Z z := by
    rintro z m ⟨f,l,d⟩
    have e := (good f l).resolve_left (fun t => none ⟨_,l,t⟩)
    exact d.elim (fun h => e.1 (h ▸ m)) (fun h => e.2 (h ▸ m))
  have outT : ∀ z, T.v z → H.Out z := fun z m =>
    (inc _ m).elim (fun v => out _ v (nz _ m)) (fun w => w.1.1)
  rcases rest with m|⟨u,v,W,⟨_,tb⟩,e,w,d⟩
  · exact nz _ (m _ q.ends.2) zb
  have ov := outT _ (d _ w.ends.1)
  have ib := Block.Scene.carry (A:=T.v) (B:=fun z => H.Touch z b) w d
    (touch_extend tb ov (H.G.sym e)) (fun _ _ _ m adj h => touch_extend h (outT _ m) (H.G.sym adj))
  exact off (.inr ⟨_,ix _ ib.1 xi,ib⟩)
end LW.Multi.Net
