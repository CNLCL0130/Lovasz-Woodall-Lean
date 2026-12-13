import LovaszWoodall.ExtraJoin
namespace LW.HopOne.Arena
variable {n : Nat} {H : Arena n} {a b x y z t v : V n} {A B D : Region n}
  {P Q U W : Trace n} {k m l : Nat} {f g : Edge n}

def Found (H : Arena n) (A B : Region n) :=
  ∃ a b P, A a ∧ B b ∧ (¬ B a ∨ ¬ A b) ∧ Path H.G.adj a b P ∧ Good H.E P ∧
    (∀ i, P.v i → H.base i ∨ H.Out i) ∧ ∀ e ∈ H.M, H.C.e e → P.e e

theorem descend (p : Path H.G.adj a b P) (ma : H.exactAt A k a) (mb : H.exactAt B m b)
    (l : H.sep (H.before A k) (H.atLevel B m)) (r : H.sep (H.atLevel A k) (H.before B m))
    (sound : H.soundAt (H.before A k) (H.before B m) P)
    (onC : ∀ i, A i → H.C.v i)
    (valid : k+m=0 → ¬ B a ∨ ¬ A b) : H.Found A B := by
  induction fuel : k+m using Nat.strongRecOn generalizing k m a b P with
  | ind z ih =>
  cases k with
  | succ k =>
    obtain ⟨t,j,T,le,mt,nt,q,s⟩ := lower p ma l sound
    exact ih (j+m) (by omega) q mt mb
      (sep_sub l (fun _ h => atLevel_mono le (before_atLevel h)) (fun _ h => h))
      (sep_sub r (fun _ h => atLevel_mono (by omega : j ≤ k+1) h) (fun _ h => h))
      s (fun _ => .inl (fun u => nt (atLevel_mono (Nat.zero_le m) u))) rfl
  | zero =>
    cases m with
    | succ m =>
      obtain ⟨t,j,T,le,mt,nt,q,s⟩ := lower (reversePath p) mb (sep_sym r) (sound_swap sound)
      exact ih (0+j) (by omega) (reversePath q) ma mt
        (sep_sub l (fun _ h => h) (fun _ h => atLevel_mono (by omega : j ≤ m+1) h))
        (sep_sub r (fun _ h => h) (fun _ h => atLevel_mono le (before_atLevel h)))
        (sound_swap s) (fun _ => .inr nt) rfl
    | zero =>
      have t := sound.2.2.resolve_right (fun h => h _ p.ends.1 (onC _ ma.1))
      exact ⟨_,_,_,ma.1,mb.1,valid rfl,p,sound.1,fun _ u => (sound.2.1 _ u).1,
        fun _ m e => t _ (.inl ⟨m,e⟩)⟩

theorem open_arc (ma : H.exactAt A k a) (mb : H.exactAt B m b)
    (l : Separated H.G H.M H.C (H.before A k) (H.atLevel B m))
    (r : Separated H.G H.M H.C (H.atLevel A k) (H.before B m))
    (seg : OnSegment H.G H.M H.C a b) (ne : a ≠ b)
    (nonempty : ∃ i ∈ H.M, H.C.e i) :
    ∃ T, Path H.G.adj a b T ∧ H.soundAt (H.before A k) (H.before B m) T := by
  let L := locks H.G H.M H.C (H.before A k) (H.before B m)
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
  refine ⟨_,reversePath t,sound_cycle sub ?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1

theorem initial (ma : H.exactAt A k a) (mb : H.exactAt B m b)
    (l : H.sep (H.before A k) (H.atLevel B m)) (r : H.sep (H.atLevel A k) (H.before B m))
    (e : H.unit a b) (ne : a ≠ b) :
    ∃ T, Path H.G.adj a b T ∧ H.soundAt (H.before A k) (H.before B m) T := by
  rcases e with s|s
  · exact open_arc ma mb (weak l) (weak r) s ne H.used
  obtain ⟨T,t,h,_⟩ := pair_block (A:=H.before A k) (B:=H.before B m) s
    (fun h => ma.2 h.1) (fun h => mb.2 h.2)
  exact ⟨_,t,h⟩

theorem hopping (no : ¬ H.Found A B) (onC : ∀ i, A i → H.C.v i)
    (start : H.sep A B) (k m : Nat) : H.sep (H.atLevel A k) (H.atLevel B m) := by
  induction fuel : k+m using Nat.strongRecOn generalizing k m with
  | ind z ih =>
  have l : H.sep (H.before A k) (H.atLevel B m) := by
    cases k with
    | zero => exact fun _ _ h => False.elim h
    | succ k => exact ih (k+m) (by omega) k m rfl
  have r : H.sep (H.atLevel A k) (H.before B m) := by
    cases m with
    | zero => exact fun _ _ _ h => False.elim h
    | succ m => exact ih (k+m) (by omega) k m rfl
  intro a b ma mb e
  apply Classical.byContradiction
  intro ne
  have ea : H.exactAt A k a := ⟨ma,fun h => ne (l _ _ h mb e)⟩
  have eb : H.exactAt B m b := ⟨mb,fun h => ne (r _ _ ma h e)⟩
  obtain ⟨T,p,s⟩ := initial ea eb l r e ne
  apply no (descend p ea eb l r s onC ?_)
  intro z
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp z
  exact (ne (start _ _ ma mb e)).elim

theorem separation (no : ¬ H.Found A B) (onC : ∀ i, A i → H.C.v i)
    (start : H.sep A B) : H.sep (H.finalSet A) (H.finalSet B) := by
  rintro i j ⟨k,m⟩ ⟨l,t⟩
  exact hopping no onC start k l i j m t
#print axioms separation
end LW.HopOne.Arena
