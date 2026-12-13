import LovaszWoodall.Extra
namespace LW.HopOne
open Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b t v x y : V n} {A B D : Region n} {f : Edge n}

theorem cut_all (cy : Cycle G.adj C) (u : Path G.adj a t U) (w : Path G.adj v b W)
    (d : Apart U.v W.v) (intact : Intact G M C A (glue U W t v))
    (cross : Band G M C A (t,v)) (sep : Separated G M C A B)
    (lower : ∀ i, D i → A i) (none : ∀ i, Zone M C U t i → ¬ D i)
    (z : Zone M C U t x) :
    ∃ L, Path G.adj a x L ∧ (∀ i, L.v i → U.v i) ∧
      ∀ e, e ∈ M ∨ Protect G M C D B e → (glue U W t v).e e → L.e e ∨ W.e e := by
  have free : ∀ i j, Zone M C U t i → Street M C (i,j) →
      Free (M ++ locks G M C D B) i j := by
    intro i j zi st
    intro e m
    rcases List.mem_append.mp m with h|h
    · exact st.2 _ h
    refine unlocked st ?_ ?_ _ h
    · intro h
      obtain ⟨k,m,l⟩ := band_end u w d (A:=D) (fun e o => intact e (o.mono lower)) h zi
      exact none k m l
    intro h
    have ct := (cy.inc cross.street.1).1
    obtain ⟨l,_,_,ml,_,s,_⟩ := h.ends cy
    exact cross.excludes cy sep (segment_chain cy (seg_sym cy (zi.seg cy ct)) s) ml
  have reach : WalkIn (M ++ locks G M C D B) U t x := by
    intro S ht step
    exact (z (fun i => Zone M C U t i ∧ S i) ⟨root,ht⟩
      (fun i j m e s => ⟨m.1.step e s,step _ _ m.2 e (free _ _ m.1 s)⟩)).2
  obtain ⟨L,l,sub,k⟩ := trim_free (reversePath u) reach
  refine ⟨_,reversePath l,sub,?_⟩
  intro e p edge
  have mem : e ∈ M ++ locks G M C D B := List.mem_append.mpr (p.imp_right locked.mpr)
  rcases (show U.e e ∨ W.e e ∨ Same e t v from edge) with h|h|h
  · exact .inl (k _ mem h)
  · exact .inr h
  exact (free _ _ root cross.street e mem h).elim
end LW.HopOne

namespace LW.HopOne.Arena
variable {n : Nat} {H : Arena n} {a b x y z t v : V n} {A B D : Region n}
  {P Q U W : Trace n} {k m l : Nat} {f g : Edge n}

theorem pivot (p : Path H.G.adj a b P) (hv : H.mid (H.atLevel A k) v)
    (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (intact : Intact H.G H.M H.C (H.atLevel A k) P) :
    ∃ t l L W, l ≤ k ∧ H.exactAt A l t ∧ ¬ H.atLevel B m t ∧
      Path H.G.adj a t L ∧ Path H.G.adj v b W ∧ Apart L.v W.v ∧
      (∀ i, L.v i ∨ W.v i → P.v i) ∧
      ∀ e, e ∈ H.M ∨ Protect H.G H.M H.C (H.before A l) (H.before B m) e →
        P.e e → L.e e ∨ W.e e := by
  have hit : P.v v := by
    obtain ⟨_,_,_,h,_⟩ := hv
    exact (p.inc (intact _ h)).1
  have va : v ≠ a := fun eq => Inner.not_end p intact (eq ▸ hv)
  obtain ⟨z,W,U,r,u,_,dis,eq⟩ := Fan.split_vertex (reversePath p) hit va
  rw [glue_rev] at eq
  subst P
  have w := reversePath r
  have q := reversePath u
  have cross := Inner.cross q w dis.symm intact hv
  have witnesses := band_end q w dis.symm intact cross root
  obtain ⟨t,l,zt,le,mt,minimal⟩ := find_min witnesses
  have sub : ∀ i, H.before A l i → H.atLevel A k i := fun _ h => atLevel_mono le (before_atLevel h)
  have sep' := (weak sep).sub (fun _ h => h) (fun _ h => before_atLevel h)
  obtain ⟨L,lp,ls,keep⟩ := cut_all H.cy q w dis.symm intact cross sep' sub minimal zt
  have clear := cross.excludes H.cy (weak sep) (zt.seg H.cy (H.cy.inc cross.street.1).1)
  exact ⟨_,_,_,_,le,mt,clear,lp,w,fun _ i j => dis _ j (ls _ i),
    fun _ h => h.imp_left (ls _),keep⟩

theorem lower_used (p : Path H.G.adj a b P) (ma : H.exactAt A (k+1) a)
    (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (sound : H.soundAt (H.atLevel A k) (H.before B m) P)
    (v : V n) (hv : H.mid (H.atLevel A k) v) (jump : H.Jump a v)
    (prot : ∀ f, Protect H.G H.M H.C (H.atLevel A k) (H.before B m) f → P.e f) :
    ∃ t l T, l ≤ k ∧ H.exactAt A l t ∧ ¬ H.atLevel B m t ∧
      Path H.G.adj t b T ∧ H.soundAt (H.before A l) (H.before B m) T := by
  obtain ⟨t,l,L,W,le,mt,nt,u,w,d,sub,keep⟩ :=
    pivot p hv sep (fun _ z => prot _ (.inr (.inl z)))
  have inc : ∀ i, H.before A l i → H.atLevel A k i := fun _ h => atLevel_mono le (before_atLevel h)
  obtain ⟨T,q,kp,z⟩ := splice (A:=H.before A l) (B:=H.before B m) u w d jump (by
    intro i ia iv
    have off : ¬ P.v i := fun e => ((sound.2.1 i e).2.1 v iv).1 (.inl hv)
    exact ⟨fun m => off (sub _ (.inl m)),fun m => off (sub _ (.inr m)),
      clean_jump ma sep (.inl hv) le ia iv⟩)
  refine ⟨_,_,_,le,mt,nt,q,?_,?_,.inl ?_⟩
  · intro e me
    rcases sound.1 _ me with h|h
    · exact .inl (kp _ (keep _ (.inl (H.sub _ me)) h))
    have no : ∀ i, T.v i → ¬ EndOf e i := by
      intro i vi
      rcases z _ vi with j|j|j
      · exact fun a => a.elim (fun eq => h.1 (eq ▸ sub _ (.inl j))) (fun eq => h.2 (eq ▸ sub _ (.inl j)))
      · exact fun a => a.elim (fun eq => h.1 (eq ▸ sub _ (.inr j))) (fun eq => h.2 (eq ▸ sub _ (.inr j)))
      exact avoid_extra j.1 me
    exact .inr ⟨fun k => no _ k (.inl rfl),fun k => no _ k (.inr rfl)⟩
  · intro i m
    rcases z _ m with j|j|j
    · exact allowed_down (sound.2.1 _ (sub _ (.inl j))) inc
    · exact allowed_down (sound.2.1 _ (sub _ (.inr j))) inc
    exact j.2
  intro e h
  exact kp _ (keep _ (.inr h) (prot _ (h.imp_right (Or.imp_left (fun j => j.mono inc)))))
end LW.HopOne.Arena
