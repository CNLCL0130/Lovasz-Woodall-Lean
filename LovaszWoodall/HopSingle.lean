import LovaszWoodall.HopDescent
namespace LW.HopOne.Board
variable {n : Nat} {H : Board n} {a b v : V n} {P : Trace n} {A B : Region n} {k m : Nat}

theorem initial_arc (ma : H.Exact A k a) (mb : H.Exact B m b)
    (l : Separated H.G H.M H.C (H.prev A k) (H.layer B m))
    (r : Separated H.G H.M H.C (H.layer A k) (H.prev B m))
    (seg : OnSegment H.G H.M H.C a b) (ne : a ≠ b)
    (nonempty : ∃ i ∈ H.M, H.C.e i) :
    ∃ T, Path H.G.adj a b T ∧ H.Sound (H.prev A k) (H.prev B m) T := by
  let L := locks H.G H.M H.C (H.prev A k) (H.prev B m)
  have step : ∀ i j, OnSegment H.G H.M H.C a i → Street H.M H.C (i,j) →
      Free L i j := by
    intro i j s t
    apply unlocked t
    · intro h
      exact h.excludes H.cy l (segment_chain H.cy s seg) mb.1
    intro h
    exact h.excludes H.cy (r.sym H.cy) (seg_sym H.cy s) ma.1
  have s' : OnSegment H.G L H.C a b := by
    obtain ⟨ca,cb,Q,q⟩ := seg
    refine ⟨ca,cb,Q,?_⟩
    have go : ∀ {i j D}, Path (fun x y => Minus H.G H.M x y ∧ H.C.e (x,y)) i j D →
        OnSegment H.G H.M H.C a i →
        Path (fun x y => Minus H.G L x y ∧ H.C.e (x,y)) i j D ∧ OnSegment H.G H.M H.C a j := by
      intro i j D t
      induction t with
      | one => exact fun h => ⟨.one _,h⟩
      | @join i x y j U W u w e d left right =>
        intro s
        obtain ⟨p,h⟩ := left s
        have xy : OnSegment H.G H.M H.C x y := by
          have dis : Apart (point x).v (point y).v := by
            intro z l r
            have eq := (show z=x from l).symm.trans (show z=y from r)
            exact d _ (eq ▸ u.ends.2) w.ends.1
          exact ⟨h.2.1,(H.cy.inc e.2).2,_,(Path.one x).join (.one y) e dis⟩
        obtain ⟨t,b⟩ := right (segment_chain H.cy (seg_sym H.cy h) xy)
        exact ⟨p.join t ⟨⟨e.1.1,step x y h ⟨e.2,e.1.2⟩⟩,e.2⟩ d,b⟩
    exact (go q (segment_self ca)).1
  obtain ⟨i,mi,hit⟩ := nonempty
  have guard : i ∈ L := locked.mpr (.inl ⟨mi,hit⟩)
  obtain ⟨T,t,sub,cover⟩ := complement_segment H.cy hit guard s' ne.symm
  refine ⟨_,reversePath t,?_,?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1
  intro z m
  exact ⟨H.off _ (sub _ m),fun _ t => (t.1.1 (sub _ m)).elim⟩

theorem hopping (no : ¬ H.PathFound A B) (nonempty : ∃ i ∈ H.M, H.C.e i) (k m : Nat) :
    Separated H.G H.M H.C (H.layer A k) (H.layer B m) := by
  induction fuel : k+m using Nat.strongRecOn generalizing k m with
  | ind z ih =>
  have l : Separated H.G H.M H.C (H.prev A k) (H.layer B m) := by
    cases k with
    | zero => exact fun _ _ h => False.elim h
    | succ k => exact ih (k+m) (by omega) k m rfl
  have r : Separated H.G H.M H.C (H.layer A k) (H.prev B m) := by
    cases m with
    | zero => exact fun _ _ _ h => False.elim h
    | succ m => exact ih (k+m) (by omega) k m rfl
  intro a b ma mb seg
  apply Classical.byContradiction
  intro ne
  have ea : H.Exact A k a := ⟨ma,fun h => ne (l _ _ h mb seg)⟩
  have eb : H.Exact B m b := ⟨mb,fun h => ne (r _ _ ma h seg)⟩
  obtain ⟨T,p,s⟩ := initial_arc ea eb l r seg ne nonempty
  exact no (descend p ea eb l r s)

def reach (H : Board n) (A : Region n) (v : V n) := ∃ i, H.layer A i v

theorem separation (no : ¬ H.PathFound A B) (nonempty : ∃ i ∈ H.M, H.C.e i) :
    Separated H.G H.M H.C (H.reach A) (H.reach B) := by
  rintro a b ⟨k,ma⟩ ⟨m,mb⟩
  exact hopping no nonempty k m a b ma mb
end LW.HopOne.Board
