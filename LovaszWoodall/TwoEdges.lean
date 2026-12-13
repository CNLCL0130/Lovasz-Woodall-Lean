import LovaszWoodall.Assembly
namespace LW
variable {n : Nat} {G : Graph n} {a b c d x y : V n} {P Q : Trace n}

theorem propagate (F : Region n) (step : ∀ u v, G.adj u v → F u → F v)
    (p : Path G.adj a b P) (h : F a) : F b := by
  induction p with
  | one => exact h
  | join _ _ e _ i j => exact j (step _ _ e (i h))

theorem fork (p : Path G.adj a b P) (hx : P.v x) :
    ∃ U W, Path G.adj a x U ∧ Path G.adj b x W ∧
    (∀ z, U.v z → P.v z) ∧ (∀ z, W.v z → P.v z) ∧
    ∀ z, U.v z → W.v z → z = x := by
  induction p with
  | one a =>
    change x = a at hx
    subst x
    exact ⟨_,_,.one a,.one a,fun _ h => h,fun _ h => h,fun _ h _ => h⟩
  | @join a b c d P Q p q e dis i j =>
    change P.v x ∨ Q.v x at hx
    rcases hx with h|h
    · obtain ⟨U,W,u,w,s,t,l⟩ := i h
      have r : Apart Q.v W.v := fun z h k => dis z (t z k) h
      refine ⟨_,_,u,(reversePath q).join w (G.sym e) r,fun z h => Or.inl (s z h),?_,?_⟩
      · intro z hz
        exact Or.elim hz Or.inr (fun k => Or.inl (t z k))
      · intro z hz hh
        exact Or.elim hh (fun k => (dis z (s z hz) k).elim) (l z hz)
    · obtain ⟨U,W,u,w,s,t,l⟩ := j h
      have r : Apart P.v U.v := fun z h k => dis z h (s z k)
      refine ⟨_,_,p.join u e r,w,?_,fun z h => Or.inr (t z h),?_⟩
      · intro z hz
        exact Or.elim hz Or.inl (fun k => Or.inr (s z k))
      · intro z hz hh
        exact Or.elim hz (fun k => (dis z k (t z hh)).elim) (fun k => l z k hh)

def Avoid (G : Graph n) (a v : V n) (Q : Trace n) :=
  ∃ R, Path G.adj a v R ∧ Apart R.v Q.v

theorem Avoid.step (h : Avoid G a x Q) (e : G.adj x y) (no : ¬Q.v y) :
    Avoid G a y Q := by
  obtain ⟨R,r,s⟩ := h
  by_cases hy : R.v y
  · obtain ⟨U,_,p,_,sub,_⟩ := r.splitAtVertex y hy
    exact ⟨_,p,fun z h => s z (sub z h)⟩
  have d : Apart R.v (point y).v := by
    intro z hz he
    exact hy ((show z = y from he) ▸ hz)
  refine ⟨_,r.join (.one y) e d,?_⟩
  intro z h k
  exact Or.elim h (fun l => s z l k) (fun l => no ((show z = y from l) ▸ k))

theorem arm (p : Path G.adj a x P) (dis : ∀ z, P.v z → Q.v z → z = x)
    (hv : P.v y) (ne : y ≠ x) : Avoid G a y Q := by
  obtain ⟨U,W,u,w,s,_,l⟩ := fork p hv
  refine ⟨_,u,?_⟩
  intro z hz hq
  have eq := dis z (s z hz) hq
  subst z
  exact ne (l x hz w.ends.1).symm

theorem eitherArm (conn : KConnected G 2)
    (p : Path G.adj a x P) (q : Path G.adj b x Q)
    (dis : ∀ z, P.v z → Q.v z → z = x) (ab : a ≠ b) (ne : y ≠ x) :
    Avoid G a y Q ∨ Avoid G b y P := by
  let F : Region n := fun v => Avoid G a v Q ∨ Avoid G b v P
  have init : ∃ z, z ≠ x ∧ F z := by
    by_cases ax : a = x
    · exact ⟨b,by exact fun e => ab (ax.trans e.symm),Or.inr (arm q (fun z u v => dis z v u) q.ends.1 (by exact fun e => ab (ax.trans e.symm)))⟩
    exact ⟨a,ax,Or.inl (arm p dis p.ends.1 ax)⟩
  obtain ⟨z,zx,hz⟩ := init
  obtain ⟨T,t,out⟩ := conn.2 [x] (by simp) z y (by simp [zx]) (by simp [ne])
  have go : ∀ {i j R}, Path G.adj i j R → (∀ v, R.v v → v ∉ [x]) → F i → F j := by
    intro i j R r
    induction r with
    | one => exact fun _ h => h
    | @join i u v j U V l r e _ ih jh =>
      intro h hi
      apply jh (fun w hw => h w (Or.inr hw))
      have vx : v ≠ x := by simpa using h v (Or.inr r.ends.1)
      by_cases vp : P.v v
      · exact Or.inl (arm p dis vp vx)
      by_cases vq : Q.v v
      · exact Or.inr (arm q (fun z t s => dis z s t) vq vx)
      exact Or.imp (fun k => Avoid.step k e vq) (fun k => Avoid.step k e vp)
        (ih (fun w hw => h w (Or.inl hw)) hi)
  exact go t out hz

def OnRoute (G : Graph n) (a b x : V n) := ∃ T, Path G.adj a b T ∧ T.v x

theorem forceEdge (conn : KConnected G 2) (ab : a ≠ b)
    (h : OnRoute G a b x) (e : G.adj x y) :
    ∃ T, Path G.adj a b T ∧ T.e (x,y) := by
  obtain ⟨T,t,hx⟩ := h
  obtain ⟨U,W,p,q,_,_,s⟩ := fork t hx
  have ne : y ≠ x := by intro he; subst y; exact G.ir _ e
  rcases eitherArm conn p q s ab ne with ⟨R,r,d⟩|⟨R,r,d⟩
  · exact ⟨_,r.join (reversePath q) (G.sym e) d,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  · exact ⟨_,p.join (reversePath r) e d.symm,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

/-- The internal block path used in Lemma 4.5, for any 2-connected graph. -/
theorem path_through_edge (conn : KConnected G 2) (ab : a ≠ b) (e : G.adj x y) :
    ∃ T, Path G.adj a b T ∧ T.e (x,y) := by
  obtain ⟨P,p,_⟩ := conn.2 [] (by simp) a b (by simp) (by simp)
  obtain ⟨Q,q,_⟩ := conn.2 [] (by simp) a x (by simp) (by simp)
  have step : ∀ u v, G.adj u v → OnRoute G a b u → OnRoute G a b v := by
    intro u v uv hu
    obtain ⟨R,r,hr⟩ := forceEdge conn ab hu uv
    exact ⟨_,r,(r.inc hr).2⟩
  exact forceEdge conn ab (propagate _ step q ⟨_,p,p.ends.1⟩) e

theorem two_case_closed : TwoEdgeCase := by
  intro n G M h k
  match M with
  | [f,g] =>
    have hf := h.mat.1 f (by simp)
    have hg := h.mat.1 g (by simp)
    have ab : f.1 ≠ f.2 := fun eq => G.ir _ (eq ▸ hf : G.adj f.2 f.2)
    have ds := h.mat.2
    simp at ds
    have co := h.conn
    rw [k] at co
    obtain ⟨P,p,hit⟩ := path_through_edge co ab hg
    have size : 3 ≤ P.size := by
      obtain ⟨U,W,u,w,s,t,l⟩ := p.splitAtVertex g.1 (p.inc hit).1
      have := u.size_two ds.1
      have := w.size_two (Ne.symm ds.2.2.1)
      omega
    refine ⟨_,⟨_,_,_,p,G.sym hf,size,rfl⟩,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl hit
  | [] => contradiction
  | [_] => simp at k
  | _::_::_::_ => simp at k

end LW
