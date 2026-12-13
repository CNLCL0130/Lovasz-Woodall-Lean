import LovaszWoodall.HopLayers
namespace LW.HopOne.Board
variable {n : Nat} {H : Board n} {a b v : V n} {P : Trace n} {A B : Region n} {k m : Nat}

theorem promote (ca : H.C.v a) (z : H.Jump a v) (u : H.mid (H.prev A k) v) :
    H.layer A k a := by
  cases k with
  | zero =>
    obtain ⟨_,_,_,l,_⟩ := u
    obtain ⟨_,_,_,h,_⟩ := l
    exact False.elim h
  | succ k => exact .inr ⟨ca,v,u,z⟩

theorem lower_end (p : Path H.G.adj a b P) (ma : H.Exact A (k+1) a)
    (sep : Separated H.G H.M H.C (H.layer A k) (H.layer B m))
    (sound : H.Sound (H.layer A k) (H.prev B m) P) :
    ∃ t l T, l ≤ k ∧ H.Exact A l t ∧ Path H.G.adj t b T ∧ H.Sound (H.prev A l) (H.prev B m) T := by
  obtain ⟨ca,v,hv,jump⟩ := Or.resolve_left ma.1 ma.2
  have hit : P.v v := by
    obtain ⟨_,_,_,h,_⟩ := hv
    exact (p.inc (sound.intact _ h)).1
  have va : v ≠ a := fun eq => Inner.not_end p sound.intact (eq ▸ hv)
  obtain ⟨z,W,U,r,u,_,dis,eq⟩ := Fan.split_vertex (reversePath p) hit va
  rw [glue_rev] at eq
  subst P
  have w := reversePath r
  have q := reversePath u
  have cross := Inner.cross q w dis.symm sound.intact hv
  have witnesses := band_end q w dis.symm sound.intact cross root
  obtain ⟨t,l,zt,le,mt,minimal⟩ := find_min witnesses
  have sub : ∀ i, H.prev A l i → H.layer A k i := fun _ h => layer_mono le (prev_layer h)
  have sep' := sep.sub (fun _ h => h) (fun _ h => prev_layer h)
  obtain ⟨L,lp,ls,keep⟩ := cut_zone H.cy q w dis.symm sound.intact cross sep' sub minimal zt
  have safe : ∀ i, H.Touch i a → H.Touch i v →
      ¬ L.v i ∧ ¬ W.v i ∧ H.Safe (H.prev A l) (H.prev B m) i := by
    intro i ia iv
    have off : ¬ (glue U W z v).v i := fun e => ((sound.2 i e).2 v iv).1 hv
    refine ⟨fun h => off (.inl (ls i h)),fun h => off (.inr h),ia.1.2,?_⟩
    intro j ij
    constructor
    · intro mid
      have early : H.layer A l a := promote ca (.inr ⟨i,ia,ij⟩) mid
      exact ma.2 (layer_mono le early)
    intro mid
    have opposite : H.layer B m v := promote (mid_cyc hv) (.inr ⟨i,iv,ij⟩) mid
    have cv := (H.cy.inc cross.street.1).2
    exact cross.flip'.excludes H.cy sep (segment_self cv) opposite
  obtain ⟨T,path,carry,s⟩ := rotate lp w (fun i m u => dis _ u (ls i m)) jump safe
  have down := sound.down sub
  refine ⟨_,_,_,le,mt,path,fun e m => carry e (keep e m (down.1 e m)),?_⟩
  intro i h
  rcases s i h with t|t|t
  · exact down.2 i (.inl (ls i t))
  · exact down.2 i (.inr t)
  exact t

def PathFound (H : Board n) (A B : Region n) :=
  ∃ a b P, A a ∧ B b ∧ Path H.G.adj a b P ∧ Apart P.v H.ban ∧
    ∀ i ∈ H.M, H.C.e i → P.e i

theorem PathFound.swap (h : H.PathFound A B) : H.PathFound B A := by
  obtain ⟨a,b,P,l,r,p,d,c⟩ := h
  exact ⟨_,_,_,r,l,reversePath p,d,c⟩

theorem descend (p : Path H.G.adj a b P) (ma : H.Exact A k a) (mb : H.Exact B m b)
    (l : Separated H.G H.M H.C (H.prev A k) (H.layer B m))
    (r : Separated H.G H.M H.C (H.layer A k) (H.prev B m))
    (sound : H.Sound (H.prev A k) (H.prev B m) P) : H.PathFound A B := by
  induction fuel : k+m using Nat.strongRecOn generalizing k m A B a b P with
  | ind z ih =>
  cases k with
  | succ k =>
    obtain ⟨t,j,T,le,mt,q,s⟩ := lower_end p ma l sound
    exact ih (j+m) (by omega) q mt mb
      (l.sub (fun _ h => layer_mono le (prev_layer h)) (fun _ h => h))
      (r.sub (fun _ h => layer_mono (by omega : j ≤ k+1) h) (fun _ h => h)) s rfl
  | zero =>
    cases m with
    | zero =>
      exact ⟨_,_,_,ma.1,mb.1,p,fun i h => (sound.2 i h).1,
        fun i mi e => sound.1 i (.inl ⟨mi,e⟩)⟩
    | succ m =>
      obtain ⟨t,j,T,le,mt,q,s⟩ := lower_end (reversePath p) mb (r.sym H.cy) sound.swap
      exact PathFound.swap (ih (j+0) (by omega) q mt ma
        ((r.sym H.cy).sub (fun _ h => layer_mono le (prev_layer h)) (fun _ h => h))
        ((l.sym H.cy).sub (fun _ h => layer_mono (by omega : j ≤ m+1) h) (fun _ h => h)) s rfl)
end LW.HopOne.Board
