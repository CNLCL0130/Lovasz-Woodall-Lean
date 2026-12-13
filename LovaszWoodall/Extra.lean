import LovaszWoodall.ShortClosed
namespace LW.HopOne
open Classical
variable {n : Nat} {a b x y z t v : V n} {A B D : Region n} {P Q U W : Trace n}
  {k m l : Nat} {f g : Edge n}

structure Arena (n : Nat) extends Board n where
  E : Matching n
  sub : ∀ e ∈ E, e ∈ M
  mat : IsMatching G M
  out : ∀ e ∈ E, ban e.1 ∧ ban e.2
  used : ∃ e ∈ M, C.e e

namespace Arena
variable (H : Arena n)
def pair (x y : V n) := ∃ f ∈ H.E, Same f x y
def base (x : V n) := H.C.v x ∨ ∃ y, H.pair x y
def unit (x y : V n) := OnSegment H.G H.M H.C x y ∨ H.pair x y
def active (A : Region n) (x : V n) := H.mid A x ∨ A x ∧ ∃ y, H.pair x y ∧ A y
def atLevel (A : Region n) : Nat → Region n
  | 0 => A
  | k+1 => fun a => atLevel A k a ∨ H.base a ∧ ∃ v, H.active (atLevel A k) v ∧ H.Jump a v
def before (A : Region n) : Nat → Region n
  | 0 => fun _ => False
  | k+1 => H.atLevel A k
def exactAt (A : Region n) (k : Nat) (a : V n) := H.atLevel A k a ∧ ¬ H.before A k a
def finalSet (A : Region n) (a : V n) := ∃ k, H.atLevel A k a
def sep (A B : Region n) := ∀ i j, A i → B j → H.unit i j → i=j
def clearAt (x : V n) (B : Region n) := ¬ B x ∧ ∀ y, H.unit x y → ¬ B y
def allowed (A B : Region n) (z : V n) :=
  (H.base z ∨ H.Out z) ∧ (∀ v, H.Touch z v → ¬ H.active A v ∧ ¬ H.active B v) ∧
  ∀ w, H.pair z w → ¬ (A z ∧ A w) ∧ ¬ (B z ∧ B w)
def soundAt (A B : Region n) (P : Trace n) :=
  Good H.E P ∧ (∀ z, P.v z → H.allowed A B z) ∧
  ((∀ f, Protect H.G H.M H.C A B f → P.e f) ∨ Apart P.v H.C.v)

variable {H}
theorem pair_sym (e : H.pair x y) : H.pair y x := by
  obtain ⟨_,m,o⟩ := e; exact ⟨_,m,flip.mp o⟩

theorem pair_ban (e : H.pair x y) : H.ban x := by
  obtain ⟨_,m,o⟩ := e
  exact o.elim (fun k => k.1 ▸ (H.out _ m).1) (fun k => k.2 ▸ (H.out _ m).2)

theorem pair_adj (e : H.pair x y) : H.G.adj x y := by
  obtain ⟨_,m,o⟩ := e
  have z := H.mat.1 _ (H.sub _ m)
  rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
  · exact z
  exact H.G.sym z

theorem incident (m : f ∈ H.E) (o : Same f x y) (l : g ∈ H.E) (u : EndOf g x) : g=f := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,c,d⟩ := disjoint_matching H.mat (H.sub _ m) (H.sub _ l) ne
  rcases o with ⟨rfl,_⟩|⟨_,rfl⟩ <;> rcases u with z|z <;> first
    | exact a z.symm
    | exact b z.symm
    | exact c z.symm
    | exact d z.symm

theorem pair_unique (e : H.pair x y) (d : H.pair x z) : y=z := by
  obtain ⟨f,m,o⟩ := e
  obtain ⟨g,l,t⟩ := d
  have eq := incident (H:=H) m o l (t.elim (fun k => .inl k.1.symm) (fun k => .inr k.2.symm))
  subst g
  rcases o with ⟨u,v⟩|⟨u,v⟩ <;> rcases t with ⟨i,j⟩|⟨i,j⟩ <;> subst_vars <;> first | rfl | assumption | exact Eq.symm (by assumption)

theorem unit_sym (h : H.unit x y) : H.unit y x := h.imp (seg_sym H.cy) pair_sym
theorem sep_sym (s : H.sep A B) : H.sep B A := fun _ _ m k e => (s _ _ k m (unit_sym e)).symm
theorem weak (s : H.sep A B) : Separated H.G H.M H.C A B :=
  fun _ _ m k e => s _ _ m k (.inl e)
theorem sep_sub (s : H.sep A B) {L R : Region n}
    (l : ∀ i, L i → A i) (r : ∀ i, R i → B i) : H.sep L R :=
  fun _ _ m k => s _ _ (l _ m) (r _ k)

theorem active_base (e : H.active A x) : H.base x := by
  rcases e with k|⟨_,y,t,_⟩
  · exact .inl (Board.mid_cyc k)
  exact .inr ⟨_,t⟩

theorem clear (s : H.sep A B) (e : H.active A x) : H.clearAt x B := by
  rcases e with k|⟨l,y,t,r⟩
  · have c := Board.mid_cyc k
    obtain ⟨_,_,_,p,_⟩ := k
    refine ⟨p.excludes H.cy (weak s) (segment_self c),?_⟩
    rintro i (u|u)
    · exact p.excludes H.cy (weak s) u
    exact (H.off _ c (pair_ban u)).elim
  have ne : x ≠ y := by intro eq; subst y; exact H.G.ir x (pair_adj t)
  refine ⟨fun m => ne (s _ _ r m (.inr (pair_sym t))).symm,?_⟩
  rintro i (u|u) m
  · exact H.off _ u.1 (pair_ban t)
  exact ne ((s _ _ l m (.inr u)).trans (pair_unique u t))

theorem active_mono (e : H.active A x) (l : ∀ i, A i → B i) : H.active B x := by
  rcases e with k|⟨p,y,o,q⟩
  · exact .inl (Board.mid_mono k l)
  exact .inr ⟨l _ p,_,o,l _ q⟩
theorem atLevel_mono (le : k ≤ l) (h : H.atLevel A k a) : H.atLevel A l a := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem before_atLevel (h : H.before A k a) : H.atLevel A k a := by
  cases k with
  | zero => exact False.elim h
  | succ => exact .inl h

theorem before_mono (le : k ≤ l) (h : H.before A k a) : H.before A l a := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    cases l with
    | zero => omega
    | succ l => exact atLevel_mono (by omega : k ≤ l) (show H.atLevel A k a from h)

theorem find_min (ex : ∃ a, D a ∧ H.atLevel A k a) :
    ∃ a l, D a ∧ l ≤ k ∧ H.exactAt A l a ∧ ∀ i, D i → ¬ H.before A l i := by
  induction k with
  | zero =>
    obtain ⟨a,d,m⟩ := ex
    exact ⟨a,0,d,by omega,⟨m,fun e => e⟩,fun _ _ e => e⟩
  | succ k ih =>
    by_cases e : ∃ a, D a ∧ H.atLevel A k a
    · obtain ⟨a,l,h,u,m,n⟩ := ih e
      exact ⟨a,l,h,by omega,m,n⟩
    obtain ⟨a,d,m⟩ := ex
    exact ⟨a,k+1,d,by omega,⟨m,fun t => e ⟨_,d,t⟩⟩,fun _ h t => e ⟨_,h,t⟩⟩


theorem allowed_down (e : H.allowed A B z) (l : ∀ i, D i → A i) : H.allowed D B z :=
  ⟨e.1,fun i m => ⟨fun t => (e.2.1 i m).1 (active_mono t l),(e.2.1 i m).2⟩,
    fun w p => ⟨fun t => (e.2.2 w p).1 ⟨l _ t.1,l _ t.2⟩,(e.2.2 w p).2⟩⟩

theorem allowed_cyc (m : H.C.v z) : H.allowed A B z :=
  ⟨.inl (.inl m),fun _ t => (t.1.1 m).elim,fun _ p => (H.off _ m (pair_ban p)).elim⟩

theorem sound_swap (h : H.soundAt A B P) : H.soundAt B A P :=
  ⟨h.1,fun i m => ⟨(h.2.1 i m).1,fun _ t => ((h.2.1 i m).2.1 _ t).symm,
    fun _ p => ((h.2.1 i m).2.2 _ p).symm⟩,
    h.2.2.imp_left (fun k _ m => k _ (m.imp_right Or.symm))⟩

theorem promote (ca : H.base a) (z : H.Jump a v) (u : H.active (H.before A k) v) :
    H.atLevel A k a := by
  cases k with
  | zero =>
    rcases u with h|h
    · obtain ⟨_,_,_,⟨_,_,_,m,_⟩,_⟩ := h; exact False.elim m
    exact False.elim h.1
  | succ k => exact .inr ⟨ca,v,u,z⟩

theorem clean_jump (ma : H.exactAt A (k+1) a) (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (hv : H.active (H.atLevel A k) v) (le : l ≤ k) (ia : H.Touch z a) (iv : H.Touch z v) :
    H.allowed (H.before A l) (H.before B m) z := by
  have ca := (Or.resolve_left ma.1 ma.2).1
  refine ⟨.inr ia.1,?_,fun _ e => (ia.1.2 (pair_ban e)).elim⟩
  intro i t
  exact ⟨fun e => ma.2 (atLevel_mono le (promote ca (.inr ⟨_,ia,t⟩) e)),
    fun e => (clear sep hv).1 (promote (active_base hv) (.inr ⟨_,iv,t⟩) e)⟩

theorem avoid_extra (m : H.Out a) (e : f ∈ H.E) : ¬ EndOf f a :=
  fun z => z.elim (fun h => m.2 (h.symm ▸ (H.out _ e).1)) (fun h => m.2 (h.symm ▸ (H.out _ e).2))

theorem splice (u : Path H.G.adj a t U) (w : Path H.G.adj v b W)
    (dis : Apart U.v W.v) (jump : H.Jump a v)
    (good : ∀ i, H.Touch i a → H.Touch i v → ¬ U.v i ∧ ¬ W.v i ∧ H.allowed A B i) :
    ∃ T, Path H.G.adj t b T ∧ (∀ f, U.e f ∨ W.e f → T.e f) ∧
      ∀ i, T.v i → U.v i ∨ W.v i ∨ (H.Out i ∧ H.allowed A B i) := by
  rcases jump with e|⟨z,l,r⟩
  · exact ⟨_,(reversePath u).join w e dis,
      fun f m => Or.imp_right Or.inl m,fun i m => Or.imp_right Or.inl m⟩
  obtain ⟨i,j,Q,q,ai,jv,touch⟩ := Board.touch_path l r
  have ok := fun y m => good y (touch y m).1 (touch y m).2
  have uq : Apart U.v Q.v := fun y m h => (ok y h).1 m
  have d : Apart (glue U Q a i).v W.v :=
    fun y h m => Or.elim h (fun t => dis y t m) (fun t => (ok y t).2.1 m)
  refine ⟨_,((reversePath u).join q ai uq).join w jv d,fun _ m => Or.imp Or.inl Or.inl m,?_⟩
  intro y h
  exact Or.elim h (fun m => Or.elim m Or.inl (fun k => .inr (.inr ⟨(touch y k).1.1,(ok y k).2.2⟩)))
    (fun m => .inr (.inl m))
end Arena
end LW.HopOne
