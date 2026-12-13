import LovaszWoodall.Core
namespace LW.HopOne.Board
variable {n : Nat} {H : Board n} {a z b : V n} {A : Region n}

theorem touch_near (out : H.Out z) (e : H.G.adj z a) : H.Touch z a :=
  ⟨out,z,_,.one _,e⟩

theorem touch_extend (t : H.Touch z a) (o : H.Out b) (e : H.G.adj b z) :
    H.Touch b a := by
  obtain ⟨m,i,Q,q,adj⟩ := t
  have bz : H.dead.adj b z := ⟨e,o,m⟩
  have dis : Apart (point b).v (point z).v := by
    intro i l r
    exact H.dead.ir z (((show i=b from l).symm.trans (show i=z from r)) ▸ bz)
  obtain ⟨_,p⟩ := path_chain ((Path.one _).join (.one _) bz dis) q
  exact ⟨o,_,_,p,adj⟩

theorem touch_arm (h : H.Touch z a) (e : H.G.adj b z) :
    Arm H.G (fun i => H.Touch i a) b a := by
  obtain ⟨out,i,Q,q,adj⟩ := h
  refine .via e (q.mono (fun _ _ m => m.1)) adj ?_
  intro v m
  obtain ⟨_,_,l,r,_⟩ := fork q m
  exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _ => h.2.2) l out,_,_,reversePath r,adj⟩

theorem closed (ca : H.C.v a) (j : H.Jump a b) (m : H.mid (H.reach A) b) :
    H.reach A a := by
  have band : ∀ e, Band H.G H.M H.C (H.reach A) e → ∃ k, Band H.G H.M H.C (H.layer A k) e := by
    rintro e ⟨i,t,P,⟨k,l⟩,⟨w,r⟩,p,s,h⟩
    exact ⟨k+w,_,_,_,layer_mono (Nat.le_add_right k w) l,layer_mono (Nat.le_add_left w k) r,p,s,h⟩
  obtain ⟨i,t,ne,l,r⟩ := m
  obtain ⟨u,x⟩ := band _ l
  obtain ⟨w,y⟩ := band _ r
  have z : H.mid (H.layer A (u+w)) b :=
    ⟨_,_,ne,x.mono (fun _ => layer_mono (Nat.le_add_right u w)),
      y.mono (fun _ => layer_mono (Nat.le_add_left w u))⟩
  exact ⟨u+w+1,.inr ⟨ca,b,z,j⟩⟩
end LW.HopOne.Board

namespace LW.Block
open HopOne
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {D : Region n}
  {a b x y z : V n} {f : Edge n}

structure Scene (n : Nat) where
  G : Graph n
  M : Matching n
  C : Trace n
  f : Edge n
  D : Region n
  h : Hyp G M
  k : 3 ≤ M.length
  mx : Maximal G M
  best : Best G M C
  mf : f ∈ M
  o : Omits G M f C
  core : MaxCore G C f D

namespace Scene
variable (S : Scene n)
def aux : Board n := ⟨S.G,S.M,S.C,S.D,S.o.1,S.core.1.off.symm⟩
def wing (a : V n) := fun z => S.aux.Touch z a
def whole := fun z => S.D z ∨ ∃ a, S.D a ∧ S.wing a z
def board : Board n :=
  ⟨S.G,S.M,S.C,S.whole,S.o.1,fun z h q => q.elim (S.core.1.off.symm _ h)
    (fun m => by obtain ⟨_,_,w⟩ := m; exact w.1.1 h)⟩
def seed (a : V n) := fun i => S.C.v i ∧ (S.G.adj a i ∨ ∃ z, S.wing a z ∧ S.G.adj z i)
def marks (a : V n) := S.board.reach (S.seed a)
def inside (a : V n) := S.board.mid (S.marks a)
def rim (a : V n) := fun i => S.marks a i ∧ ¬ S.inside a i
def area (a : V n) := fun i => S.wing a i ∨ S.inside a i ∨ ∃ z, S.inside a z ∧ S.board.Touch i z

theorem one : score S.C S.M + 1 = S.M.length :=
  one_missing_score (matching_nd S.h.mat) S.mf S.o.2.2.1
    (fun i m d => Classical.byContradiction (fun no => d (S.o.2.2.2 i m no)))

theorem hit : ∃ i ∈ S.M, S.C.e i := by
  apply Classical.byContradiction
  intro no
  have sm := only_one (f:=S.f) (C:=S.C) (matching_nd S.h.mat)
    (fun i mi ci => (no ⟨i,mi,ci⟩).elim)
  have := S.k
  have := S.one
  omega

variable {S}
theorem distinct (da : S.D a) (db : S.D b) (ne : a ≠ b) :
    Apart (S.wing a) (S.wing b) := by
  intro i h k
  obtain ⟨u,v,P,p,au,vb,t⟩ := Board.touch_path h k
  exact ear S.core da db ne au vb p (fun _ m => (t _ m).1.1.2) (fun _ m => (t _ m).1.1.1)

theorem arm (h : S.seed a x) : Arm S.G (S.wing a) x a := by
  rcases h.2 with e|⟨z,m,e⟩
  · exact .direct (S.G.sym e)
  exact Board.touch_arm m (S.G.sym e)

theorem no_path (da : S.D a) (db : S.D b) (ne : a ≠ b) :
    ¬ S.board.PathFound (S.seed a) (S.seed b) := by
  rintro ⟨x,y,Q,s,t,q,off,cov⟩
  obtain ⟨T,p,sub,hit⟩ := S.core.1.join _ _ da db ne
  obtain ⟨i,j,P,l,w,xi,jy,e⟩ := glue_block (W:=S.whole) (arm s) (arm t) p hit
    (distinct da db ne) (fun _ h k => h.1.2 (sub _ k)) (fun _ h k => h.1.2 (sub _ k))
    (by
      intro z m
      rcases m with h|h|h
      · exact .inr ⟨a,da,h⟩
      · exact .inr ⟨b,db,h⟩
      exact .inl (sub _ h))
  have dis : Apart Q.v P.v := fun i h m => off i h (w i m)
  have ij : i ≠ j := by
    intro eq; subst j
    rcases peel l with ⟨_,rfl⟩|⟨_,_,r,_,no,_⟩
    · exact False.elim e
    exact no r.ends.2
  apply S.mx.1
  refine ⟨_,⟨_,_,_,q.join (reversePath l) (S.G.sym jy) dis,S.G.sym xi,?_,rfl⟩,?_⟩
  · have := q.size_pos
    have := l.size_two ij
    simp only [glue]; omega
  intro g m
  by_cases u : S.C.e g
  · exact .inl (.inl (cov g m u))
  exact .inl (.inr (.inl ((S.o.2.2.2 g m u).symm ▸ e)))

theorem separate (da : S.D a) (db : S.D b) (ne : a ≠ b) :
    Separated S.G S.M S.C (S.marks a) (S.marks b) :=
  Board.separation (no_path da db ne) S.hit

theorem marked (m : S.marks a x) : S.C.v x := by
  obtain ⟨_,h⟩ := m
  exact Board.layer_cyc (fun _ m => m.1) h

theorem init (m : S.seed a x) : S.marks a x := ⟨0,m⟩

theorem exclude (da : S.D a) (db : S.D b) (i : S.inside a x) (m : S.marks b x) : b=a := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,_,l,_⟩ := i
  exact l.excludes S.o.1 (separate da db (Ne.symm ne)) (segment_self (marked m)) m
end Scene
end LW.Block
