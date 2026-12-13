import LovaszWoodall.HopCut
namespace LW.HopOne
variable {n : Nat} {a b i j v t z : V n} {P Q U W : Trace n}
  {A B D : Region n} {k m l : Nat}

structure Board (n : Nat) where
  G : Graph n
  M : Matching n
  C : Trace n
  ban : Region n
  cy : Cycle G.adj C
  off : Apart C.v ban

namespace Board
variable (H : Board n)
def Out (z : V n) := ¬ H.C.v z ∧ ¬ H.ban z
def dead : Graph n where
  adj i j := H.G.adj i j ∧ H.Out i ∧ H.Out j
  sym := fun h => ⟨H.G.sym h.1,h.2.2,h.2.1⟩
  ir := fun i h => H.G.ir i h.1

def Touch (z a : V n) :=
  H.Out z ∧ ∃ i Q, Path H.dead.adj z i Q ∧ H.G.adj i a

def Jump (a b : V n) := H.G.adj a b ∨ ∃ z, H.Touch z a ∧ H.Touch z b

def mid (A : Region n) := Inner H.G H.M H.C A
def layer (A : Region n) : Nat → Region n
  | 0 => A
  | k+1 => fun a => layer A k a ∨ H.C.v a ∧ ∃ v, H.mid (layer A k) v ∧ H.Jump a v
def prev (A : Region n) : Nat → Region n
  | 0 => fun _ => False
  | k+1 => H.layer A k
def Exact (A : Region n) (k : Nat) (a : V n) :=
  H.layer A k a ∧ ¬ H.prev A k a

def Safe (A B : Region n) (z : V n) :=
  ¬ H.ban z ∧ ∀ v, H.Touch z v → ¬ H.mid A v ∧ ¬ H.mid B v

def Sound (A B : Region n) (P : Trace n) :=
  (∀ f, Protect H.G H.M H.C A B f → P.e f) ∧ (∀ z, P.v z → H.Safe A B z)

variable {H}
theorem layer_mono (le : k ≤ l) (h : H.layer A k a) : H.layer A l a := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem prev_layer (h : H.prev A k a) : H.layer A k a := by
  cases k with
  | zero => exact False.elim h
  | succ => exact .inl h

theorem prev_mono (le : k ≤ l) (h : H.prev A k a) : H.prev A l a := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    cases l with
    | zero => omega
    | succ l => exact layer_mono (by omega : k ≤ l) (show H.layer A k a from h)

theorem find_min (ex : ∃ a, D a ∧ H.layer A k a) :
    ∃ a l, D a ∧ l ≤ k ∧ H.Exact A l a ∧ ∀ i, D i → ¬ H.prev A l i := by
  induction k with
  | zero =>
    obtain ⟨a,d,m⟩ := ex
    exact ⟨a,0,d,by omega,⟨m,fun e => e⟩,fun _ _ e => e⟩
  | succ k ih =>
    by_cases e : ∃ a, D a ∧ H.layer A k a
    · obtain ⟨a,l,h,u,m,n⟩ := ih e
      exact ⟨a,l,h,by omega,m,n⟩
    obtain ⟨a,d,m⟩ := ex
    exact ⟨a,k+1,d,by omega,⟨m,fun t => e ⟨_,d,t⟩⟩,fun _ h t => e ⟨_,h,t⟩⟩

theorem layer_cyc (start : ∀ z, A z → H.C.v z) (m : H.layer A k a) : H.C.v a := by
  induction k with
  | zero => exact start _ m
  | succ _ ih => exact Or.elim m ih And.left

theorem mid_cyc (m : H.mid A a) : H.C.v a := by
  obtain ⟨_,_,_,l,_⟩ := m
  exact (H.cy.inc l.street.1).1

theorem mid_mono (h : H.mid A a) (s : ∀ i, A i → B i) : H.mid B a :=
  Inner.mono h s

theorem Sound.swap (h : H.Sound A B P) : H.Sound B A P :=
  ⟨fun f q => h.1 f (Or.imp_right Or.symm q),
    fun i m => ⟨(h.2 i m).1,fun v t => ((h.2 i m).2 v t).symm⟩⟩

theorem Sound.down (h : H.Sound A B P) (l : ∀ i, D i → A i) : H.Sound D B P :=
  ⟨fun f q => h.1 f (Or.imp_right (Or.imp_left (fun e => Band.mono e l)) q),
    fun i m => ⟨(h.2 i m).1,fun v t =>
      ⟨fun d => ((h.2 i m).2 v t).1 (mid_mono d l),((h.2 i m).2 v t).2⟩⟩⟩

theorem Sound.intact (h : H.Sound A B P) : Intact H.G H.M H.C A P :=
  fun f p => h.1 f (.inr (.inl p))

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

theorem rotate (u : Path H.G.adj a t U) (w : Path H.G.adj v b W)
    (dis : Apart U.v W.v) (jump : H.Jump a v)
    (good : ∀ i, H.Touch i a → H.Touch i v → ¬ U.v i ∧ ¬ W.v i ∧ H.Safe A B i) :
    ∃ T, Path H.G.adj t b T ∧ (∀ f, U.e f ∨ W.e f → T.e f) ∧
      ∀ i, T.v i → U.v i ∨ W.v i ∨ H.Safe A B i := by
  rcases jump with e|⟨z,l,r⟩
  · exact ⟨_,(reversePath u).join w e dis,
      fun f m => Or.imp_right Or.inl m,fun i m => Or.imp_right Or.inl m⟩
  obtain ⟨i,j,Q,q,ai,jv,touch⟩ := touch_path l r
  have ok := fun y m => good y (touch y m).1 (touch y m).2
  have uq : Apart U.v Q.v := fun y m h => (ok y h).1 m
  have d : Apart (glue U Q a i).v W.v :=
    fun y h m => Or.elim h (fun t => dis y t m) (fun t => (ok y t).2.1 m)
  refine ⟨_,((reversePath u).join q ai uq).join w jv d,fun _ m => Or.imp Or.inl Or.inl m,?_⟩
  intro y h
  exact Or.elim h (fun m => Or.elim m Or.inl (fun k => .inr (.inr (ok y k).2.2)))
    (fun m => .inr (.inl m))
end Board
end LW.HopOne
