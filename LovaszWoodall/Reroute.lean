import LovaszWoodall.Contact
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}

theorem trim_before {a : V n} {P : Trace n} (h : F.Top C) (p : Path F.G.adj a x P)
    (sub : ∀ i, P.e i → C.e i) (s : OnSegment F.G F.M C x a)
    (w : WalkIn F.M P a y) (m : A y) :
    ∃ b T, Path F.G.adj b x T ∧ A b ∧ OnSegment F.G F.M C x b ∧
      (∀ z, T.v z → P.v z) ∧ (∀ i ∈ F.M, P.e i → T.e i) ∧
      ∀ z, P.v z → A z → T.v z := by
  by_cases v : A a
  · exact ⟨_,_,p,v,s,fun _ m => m,fun _ _ m => m,fun _ t _ => t⟩
  have ne : y ≠ a := fun e => v (e ▸ m)
  rcases peel p with ⟨_,rfl⟩|⟨c,Q,q,e,na,rfl⟩
  · exact (ne (w (point a).v rfl (fun _ _ _ e _ => False.elim e))).elim
  have fr : Free F.M a c := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply w (fun z => z=a) rfl
    intro i j t u f
    subst i
    rcases (show False ∨ Q.e (a,j) ∨ (a=a ∧ j=c) ∨ (a=c ∧ j=a) from u)
      with l|l|⟨_,rfl⟩|⟨_,k⟩
    · exact l.elim
    · exact (na (q.inc l).1).elim
    · exact (no f).elim
    exact k
  have z := tailWalk q na w ne
  simp only [if_pos rfl] at z
  have k := Scene.one_step h.cy (sub (a,c) (.inr (.inr (.inl ⟨rfl,rfl⟩)))) fr
  obtain ⟨_,_,t,l,r,i,g,u⟩ := trim_before h q (fun _ e => sub _ (.inr (.inl e)))
    (segment_chain h.cy (seg_sym h.cy s) k) z m
  refine ⟨_,_,t,l,r,fun _ m => .inr (i _ m),?_,?_⟩
  · intro j mj e
    exact g _ mj ((Or.resolve_left e (fun h => h)).resolve_right (fr _ mj))
  intro b t m
  exact u _ (Or.resolve_left t (fun eq => v ((show b=a from eq) ▸ m))) m
termination_by P.size
decreasing_by subst_vars; simp [glue,point]

theorem first_on (h : F.Top C) (s : OnSegment F.G F.M C x y) (ne : x ≠ y) (m : A y) :
    ∃ b T, Path F.G.adj b x T ∧ A b ∧ OnSegment F.G F.M C x b ∧
      (∀ z, T.v z → C.v z) ∧ (∀ i ∈ F.M, C.e i → T.e i) ∧
      ∀ z, C.v z → A z → T.v z := by
  obtain ⟨_,_,_,p⟩ := s
  rcases peel_rel p with ⟨e,_⟩|⟨z,Q,q,edge,na,_⟩
  · exact (ne e).elim
  obtain ⟨P,t,eq⟩ := openEdge h.cy edge.2
  change C = close P x z at eq
  have w : WalkIn F.M P z y := walk_without (y:=z) q (by
    intro i j k; rw [← eq]; exact ⟨k.2,k.1.2⟩) na
  obtain ⟨b,T,u,d,s,v,k,r⟩ := trim_before h (reversePath t)
    (by rw [eq]; exact fun _ e => .inl e) (Scene.one_step h.cy edge.2 edge.1.2) w m
  refine ⟨_,_,u,d,s,by rw [eq]; exact v,?_,by rw [eq]; exact r⟩
  intro i mi e
  rw [eq] at e
  exact k _ mi (Or.resolve_right e (edge.1.2 _ mi))

structure Change (F : Context n) (C P : Trace n) (A B : Region n) : Prop where
  top : F.Top P
  less : ∀ a z, (F.net P).Touch z a → A a ∨ B a → (F.net C).Touch z a
  drop : ∃ z, P.v z ∧ (F.net C).fringe A z

theorem Linked.change (h : F.Linked C A B) (s : OnSegment F.G F.M C x y)
    (ne : x ≠ y) (l : F.Reaches C A x) (r : F.Reaches C B y) :
    ∃ P, F.Change C P A B := by
  obtain ⟨a,u,j⟩ := l
  obtain ⟨b,v,k⟩ := r
  obtain ⟨z,zx,zy,za,zb,all⟩ := h.contact u v s ne j k
  let D : Region n := fun i => A i ∨ B i
  obtain ⟨w,T,t,m,sw,sub,keep,safe⟩ := first_on h.top s ne
    (A:=F.Reaches C D) ⟨b,.inr v,k⟩
  have zw := all _ sw m
  obtain ⟨o,i,U,p,xi⟩ := zx
  obtain ⟨_,j,W,q,jw⟩ := zw
  obtain ⟨R,r⟩ := path_chain (reversePath p) q
  have vi := propagate (G:=(F.net C).dead) (F.net C).Out (fun _ _ e _ => e.2.2) p o
  have outside : ∀ i, R.v i → (F.net C).Out i := by
    intro y m
    obtain ⟨_,_,s,_,_⟩ := fork r m
    exact propagate (G:=(F.net C).dead) (F.net C).Out (fun _ _ e _ => e.2.2) s vi
  let P := close (glue T R x i) w j
  have dis : Apart T.v R.v := fun _ m k => (outside _ k).1 (sub _ m)
  have cy : Cycle F.G.adj P := by
    refine ⟨_,_,_,t.join (r.mono (fun _ _ e => e.1)) (F.G.sym xi) dis,jw,?_,rfl⟩
    obtain ⟨f,m,e⟩ := h.top.used
    have ne : w ≠ x := by
      intro eq; subst x
      have hit := keep _ m e
      rcases peel t with ⟨_,rfl⟩|⟨_,_,p,_,n,_⟩
      · exact False.elim hit
      exact n p.ends.2
    have := t.size_two ne; have := r.size_pos; simp only [glue]; omega
  have off : Apart P.v F.Z := fun _ m t => Or.elim m (fun k => h.top.off _ (sub _ k) t)
    (fun k => (outside _ k).2 t)
  have top := h.top.replace cy off (fun _ m e => .inl (.inl (keep _ m e)))
  refine ⟨P,top,?_,⟨i,.inr r.ends.1,a,u,Net.follows ⟨vi,_,p⟩ za⟩⟩
  intro a z hit da
  obtain ⟨oz,l,L,path,e⟩ := hit
  have old : (F.net C).Out l := by
    have ol := propagate (G:=(F.net P).dead) (F.net P).Out (fun _ _ e _ => e.2.2) path oz
    exact ⟨fun c => ol.1 (.inl (safe _ c ⟨a,da,.inl e⟩)),ol.2⟩
  have step : ∀ i j, (F.net P).dead.adj i j → (F.net C).Touch i a → (F.net C).Touch j a := by
    intro i j e m
    have out : (F.net C).Out j :=
      ⟨fun c => e.2.2.1 (.inl (safe _ c ⟨a,da,.inr ⟨_,Net.touch_near m.1 e.1,m⟩⟩)),e.2.2.2⟩
    exact Net.touch_extend m out (F.G.sym e.1)
  exact propagate (G:=(F.net P).dead) (fun i => (F.net C).Touch i a) step
    (reversePath path) (Net.touch_near old e)
theorem Change.jump (h : F.Change C P A B) (m : A a ∨ B a) (e : (F.net P).Jump a b) :
    (F.net C).Jump a b := by
  rcases e with l|⟨z,p,q⟩
  · exact .inl l
  obtain ⟨o,i,Q,t,ib⟩ := q
  have step : ∀ j, Q.v j → (F.net P).Touch j a := by
    intro j v
    obtain ⟨_,_,r,_,_⟩ := fork t v
    exact Net.follows ⟨propagate (G:=(F.net P).dead) (F.net P).Out (fun _ _ e _ => e.2.2) r o,_,r⟩ p
  have ia := h.less _ _ (step i t.ends.2) m
  exact .inr ⟨_,ia,Net.touch_near ia.1 ib⟩

theorem Change.smaller (h : F.Change C P A B) (inc : ∀ i, A i → U i)
    (sub : ∀ i, U i → A i ∨ B i) :
    card ((F.net P).fringe U) < card ((F.net C).fringe U) := by
  obtain ⟨z,m,a,d,r⟩ := h.drop
  apply card_strict _ (show (F.net C).fringe U z from ⟨_,inc _ d,r⟩)
  · rintro ⟨_,_,p⟩; exact p.1.1 m
  rintro i ⟨b,x,t⟩
  exact ⟨_,x,h.less _ _ t (sub _ x)⟩
end LW.Multi.Context
