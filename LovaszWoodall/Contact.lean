import LovaszWoodall.Stage
namespace LW.Multi.Context
open Block HopOne Classical
variable {n : Nat} {F : Context n} {a b c d x y z i j : V n}
  {A B U W : Region n} {C P Q : Trace n} {f : Edge n}

def Reaches (F : Context n) (C : Trace n) (A : Region n) (x : V n) :=
  ∃ a, A a ∧ (F.net C).Jump x a

structure Linked (F : Context n) (C : Trace n) (A B : Region n) : Prop where
  top : F.Top C
  left : ∀ a, A a → F.Z a
  right : ∀ b, B b → F.Z b
  apart : Apart A B
  conn : ∀ a b, A a → B b → ∃ R, (F.net C).pool.Alt a b R ∧ ∀ i, R i → A i ∨ B i

theorem Linked.swap (h : F.Linked C A B) : F.Linked C B A := by
  refine ⟨h.top,h.right,h.left,h.apart.symm,?_⟩
  intro b a l r
  obtain ⟨_,p,s⟩ := h.conn _ _ r l
  exact ⟨_,p.rev,fun _ m => (s _ m).symm⟩

theorem Top.no_join (t : F.Top C) (p : Path F.G.adj x y P) (q : Path F.G.adj a b Q)
    (dis : Apart P.v Q.v) (px : Good F.N P) (qx : Good F.N Q)
    (keep : ∀ i ∈ F.M, C.e i → P.e i)
    (xa : F.G.adj x a) (by' : F.G.adj b y) (mf : f ∈ F.N) (hit : Q.e f) : False := by
  have ne : a ≠ b := by
    intro eq; subst b
    rcases peel q with ⟨_,rfl⟩|⟨_,_,r,_,no,_⟩
    · exact False.elim hit
    exact no r.ends.2
  have cy : Cycle F.G.adj (close (glue P Q y b) x a) := by
    refine ⟨_,_,_,p.join (reversePath q) (F.G.sym by') dis,F.G.sym xa,?_,rfl⟩
    have := p.size_pos; have := q.size_two ne; simp only [glue]; omega
  exact t.gain cy (fun _ m => (glue_good px qx y b _ m).imp_left Or.inl)
    (fun _ m e => .inl (.inl (keep _ m e))) mf (.inl (.inr (.inl hit)))

theorem Linked.intersect (h : F.Linked C A B) (l : A a) (r : B b)
    (s : OnSegment F.G F.M C x y) (ne : x ≠ y)
    (u : (F.net C).Channel x a U) (v : (F.net C).Channel y b W) :
    ∃ i, U i ∧ W i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,alt,sub⟩ := h.conn _ _ l r
  obtain ⟨_,_,_,q,xa,by',good,inc,_,m,e⟩ :=
    Net.lift_channels alt u v (fun _ a b => no ⟨_,a,b⟩)
  obtain ⟨_,mg,hit⟩ := h.top.used
  obtain ⟨_,p,ps,k⟩ := complement_segment h.top.cy hit mg s ne.symm
  apply h.top.no_join (reversePath p) q _ _ good k xa by' m e
  · intro i z t
    rcases inc _ t with d|⟨_,_,w⟩
    · exact h.top.off _ (ps _ z) ((sub _ d).elim (h.left _) (h.right _))
    exact w.1.1 (ps _ z)
  intro g mg
  exact .inr ⟨fun z => h.top.off _ (ps _ z) ⟨_,mg,.inl rfl⟩,
    fun z => h.top.off _ (ps _ z) ⟨_,mg,.inr rfl⟩⟩

theorem Linked.contact (h : F.Linked C A B) (l : A a) (r : B b)
    (s : OnSegment F.G F.M C x y) (ne : x ≠ y)
    (u : (F.net C).Jump x a) (v : (F.net C).Jump y b) :
    ∃ i, (F.net C).Touch i x ∧ (F.net C).Touch i y ∧ (F.net C).Touch i a ∧
      (F.net C).Touch i b ∧ ∀ j, OnSegment F.G F.M C x j →
        F.Reaches C (fun k => A k ∨ B k) j → (F.net C).Touch i j := by
  obtain ⟨i,⟨ix,ia⟩,iy,ib⟩ := h.intersect l r s ne (Net.channel u) (Net.channel v)
  refine ⟨_,ix,iy,ia,ib,?_⟩
  rintro j q ⟨t,m,e⟩
  by_cases jx : j=x
  · subst j; exact ix
  by_cases jy : j=y
  · subst j; exact iy
  have aux : ∃ w, (F.net C).component i w ∧ (F.net C).Touch w j := by
    rcases m with k|k
    · obtain ⟨w,⟨d,_⟩,p⟩ := h.intersect k r (segment_chain h.top.cy q s) jy
        (Net.channel e) (Net.via iy ib)
      exact ⟨_,p,d⟩
    obtain ⟨w,p,d,_⟩ := h.intersect l k q (Ne.symm jx) (Net.via ix ia) (Net.channel e)
    exact ⟨_,p,d⟩
  obtain ⟨_,⟨_,_,p⟩,m⟩ := aux
  exact Net.follows ⟨ix.1,_,reversePath p⟩ m
end LW.Multi.Context
