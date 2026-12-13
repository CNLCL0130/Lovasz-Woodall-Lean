import LovaszWoodall.TrimGood
namespace LW.Multi
open Block Classical
variable {n : Nat} {a b c d i j x y z u v : V n} {P Q : Trace n}
  {U A B : Region n} {f g : Edge n} {G : Graph n} {M : Matching n}

structure Net (n : Nat) where
  G : Graph n
  N : Matching n
  Out : Region n
  mat : IsMatching G N
  free : ∀ i, Out i → ¬ SupportedBy N i

namespace Net
variable (H : Net n)
def Z := SupportedBy H.N
def dead : Graph n where
  adj i j := H.G.adj i j ∧ H.Out i ∧ H.Out j
  sym := fun h => ⟨H.G.sym h.1,h.2.2,h.2.1⟩
  ir := fun i h => H.G.ir i h.1
def Touch (z a : V n) := H.Out z ∧ ∃ i Q, Path H.dead.adj z i Q ∧ H.G.adj i a
def Jump (a b : V n) := H.G.adj a b ∨ ∃ z, H.Touch z a ∧ H.Touch z b
def D (a b : V n) := ∃ e ∈ H.N, Same e a b
def fringe (A : Region n) (i : V n) := ∃ a, A a ∧ H.Touch i a
def whole (A : Region n) (i : V n) := A i ∨ H.fringe A i
variable {H : Net n}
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

theorem touch_path (l : H.Touch z a) (r : H.Touch z b) :
    ∃ i j Q, Path H.G.adj i j Q ∧ H.G.adj a i ∧ H.G.adj j b ∧
      ∀ t, Q.v t → H.Touch t a ∧ H.Touch t b := by
  obtain ⟨out,i,U,u,ia⟩ := l
  obtain ⟨_,j,W,w,jb⟩ := r
  obtain ⟨Q,q⟩ := path_chain (reversePath u) w
  have oi := propagate (G:=H.dead) H.Out (fun _ _ e _ => e.2.2) u out
  refine ⟨_,_,_,q.mono (fun _ _ h => h.1),H.G.sym ia,jb,?_⟩
  intro t mt
  obtain ⟨P,R,p,s,_⟩ := fork q mt
  have ot := propagate (G:=H.dead) H.Out (fun _ _ e _ => e.2.2) p oi
  exact ⟨⟨ot,_,_,reversePath p,ia⟩,⟨ot,_,_,reversePath s,jb⟩⟩

theorem twin_touch (_t : H.Touch z a) (u : H.Touch z b) (v : H.Touch i a)
    (p : ∃ T, Path H.dead.adj i z T) : H.Touch i b := by
  obtain ⟨_,q⟩ := p
  obtain ⟨_,j,_,l,e⟩ := u
  obtain ⟨_,r⟩ := path_chain q l
  exact ⟨v.1,j,_,r,e⟩

theorem sym (e : H.Jump x y) : H.Jump y x :=
  e.elim (fun t => .inl (H.G.sym t)) (fun ⟨i,l,r⟩ => .inr ⟨i,r,l⟩)

theorem match_unique (m : f ∈ M) (l : g ∈ M) (h : IsMatching G M)
    (p : EndOf f x) (q : EndOf g x) : g=f := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,c,d⟩ := disjoint_matching h m l ne
  rcases p with rfl|rfl <;> rcases q with e|e <;> first
    | exact a e.symm
    | exact b e.symm
    | exact c e.symm
    | exact d e.symm

theorem dsym (e : H.D a b) : H.D b a := by
  obtain ⟨_,m,o⟩ := e; exact ⟨_,m,flip.mp o⟩
theorem dz (e : H.D a b) : H.Z a := by
  obtain ⟨_,m,o⟩ := e; exact ⟨_,m,o.elim (fun k => .inl k.1.symm) (fun k => .inr k.2.symm)⟩
theorem dadj (e : H.D a b) : H.G.adj a b := by
  obtain ⟨_,m,o⟩ := e
  have z := H.mat.1 _ m
  rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
  · exact z
  exact H.G.sym z
theorem du (e : H.D a b) (h : H.D a c) : b=c := by
  obtain ⟨f,m,o⟩ := e
  obtain ⟨g,l,t⟩ := h
  have eq := match_unique (x:=a) m l H.mat
    (o.elim (fun k => .inl k.1.symm) (fun k => .inr k.2.symm))
    (t.elim (fun k => .inl k.1.symm) (fun k => .inr k.2.symm))
  subst g
  rcases o with ⟨u,v⟩|⟨u,v⟩ <;> rcases t with ⟨i,j⟩|⟨i,j⟩ <;> subst_vars <;>
    first | rfl | assumption | exact Eq.symm (by assumption)

def pool (H : Net n) : Pool n :=
  ⟨H.D,H.Jump,fun e => dsym e,fun i e => H.G.ir _ (dadj e),fun e => du e,
    fun e => sym e,fun e => .inl (dadj e)⟩
theorem node : H.pool.node a ↔ H.Z a := by
  constructor
  · exact fun ⟨_,e⟩ => dz e
  rintro ⟨f,m,e⟩
  rcases e with rfl|rfl
  · exact ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩

theorem cut {k : Nat} (conn : KConnected H.G k) (L : List (V n))
    (start : A a) (s : a ∉ L) (t : b ∉ L) (stop : ¬ A b)
    (_valid : ∀ i, A i → ¬ H.Out i) (last : ¬ H.Out b)
    (bd : ∀ i j, A i → ¬ H.Out j → H.Jump i j → j ∉ L → A j) : k ≤ L.length := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨P,p,free⟩ := conn.2 _ lt a b s t
  have z := Block.Scene.carry (A:=P.v) (B:=H.whole A) p (fun _ m => m) (.inl start) (by
    intro i j _ v e h
    by_cases o : H.Out j
    · right
      rcases h with u|⟨x,m,r⟩
      · exact ⟨_,u,touch_near o (H.G.sym e)⟩
      exact ⟨_,m,touch_extend r o (H.G.sym e)⟩
    left
    rcases h with u|⟨x,m,r⟩
    · exact bd _ _ u o (.inl e) (free _ v)
    exact bd _ _ m o (.inr ⟨_,r,touch_near r.1 e⟩) (free _ v))
  rcases z with h|⟨_,_,r⟩
  · exact stop h
  exact last r.1

theorem edge_out (h : H.Z a) : ¬ H.Out a := fun v => H.free _ v h

theorem branch (j : H.Jump x a) :
    Arm H.G (fun i => H.Touch i x ∧ H.Touch i a) x a := by
  rcases j with e|⟨i,l,r⟩
  · exact .direct e
  obtain ⟨_,_,_,p,e,f,h⟩ := touch_path l r
  exact .via e p f h

theorem access (t : H.Touch i x ∧ H.Touch i a) (e : H.G.adj i j) :
    Arm H.G (fun i => H.Touch i x ∧ H.Touch i a) x j := by
  obtain ⟨o,b,_,p,h⟩ := t.1
  refine .via (H.G.sym h) ((reversePath p).mono (fun _ _ k => k.1)) e ?_
  intro z m
  obtain ⟨_,_,l,r,_⟩ := fork p m
  have u : H.Touch z x :=
    ⟨propagate (G:=H.dead) H.Out (fun _ _ k _ => k.2.2) l o,_,_,reversePath r,h⟩
  exact ⟨u,twin_touch t.1 t.2 u ⟨_,reversePath l⟩⟩
end Net
end LW.Multi
