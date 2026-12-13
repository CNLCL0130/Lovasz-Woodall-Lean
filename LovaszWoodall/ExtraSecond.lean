import LovaszWoodall.ExtraHop
namespace LW.HopOne.Arena
variable {n : Nat} {H : Arena n} {a b x y z t v : V n} {A B D : Region n}
  {P Q U W : Trace n} {k m l : Nat} {f g : Edge n}

theorem minimal_arc (ma : ∀ i, OnSegment H.G H.M H.C a i → i ≠ a → ¬ H.before B m i) (mb : H.exactAt B m b)
    (l : Separated H.G H.M H.C (H.before A k) (H.atLevel B m))
    (seg : OnSegment H.G H.M H.C a b) (ne : a ≠ b)
    (nonempty : ∃ i ∈ H.M, H.C.e i) :
    ∃ T, Path H.G.adj a b T ∧ (∀ i, T.v i → H.C.v i) ∧ H.soundAt (H.before A k) (H.before B m) T := by
  let L := locks H.G H.M H.C (H.before A k) (H.before B m)
  have step : ∀ i j, OnSegment H.G H.M H.C a i → Street H.M H.C (i,j) →
      Free L i j := by
    intro i j s t
    apply unlocked t
    · intro h
      exact h.excludes H.cy l (segment_chain H.cy s seg) mb.1
    intro h
    obtain ⟨u,v,neq,p,q,z,w⟩ := h.ends H.cy
    by_cases e : u=a
    · exact ma _ (segment_chain H.cy (seg_sym H.cy s) w) (fun k => neq (e.trans k.symm)) q
    exact ma _ (segment_chain H.cy (seg_sym H.cy s) z) e p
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
  refine ⟨_,reversePath t,sub,sound_cycle sub ?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1

theorem level_final (h : H.before A k a) : H.finalSet A a := ⟨_,before_atLevel h⟩

theorem fresh (p : H.pair x z) (na : ¬ H.finalSet A z) (nb : ¬ H.finalSet B z)
    (t : H.Touch v z) : H.allowed (H.before A k) (H.before B m) v := by
  refine ⟨.inr t.1,?_,fun _ e => (t.1.2 (pair_ban e)).elim⟩
  intro i h
  have bz : H.base z := .inr ⟨_,pair_sym p⟩
  exact ⟨fun a => na ⟨_,promote bz (.inr ⟨_,t,h⟩) a⟩,fun b => nb ⟨_,promote bz (.inr ⟨_,t,h⟩) b⟩⟩

theorem second_path (p : H.pair x z) (na : ¬ H.finalSet A z) (nb : ¬ H.finalSet B z)
    (s : H.sep (H.finalSet A) (H.finalSet B))
    (mx : H.exactAt A k x) (w : V n) (other : w ≠ x) (nw : w ≠ z) (j : H.Jump z w)
    (mb : H.finalSet B b) (e : H.unit w b) (ne : b ≠ w) :
    ∃ y m T, H.exactAt B m y ∧ Path H.G.adj x y T ∧
      H.soundAt (H.before A k) (H.before B m) T := by
  obtain ⟨l,lb⟩ := mb
  obtain ⟨y,m,⟨t,h⟩,_,my,minimum⟩ :=
    find_min (D:=fun i => H.unit w i ∧ i ≠ w) ⟨b,⟨e,ne⟩,lb⟩
  obtain ⟨U,u,ok,d⟩ := pair_block (A:=H.before A k) (B:=H.before B m) p
    (fun a => na (level_final a.2)) (fun a => nb (level_final a.2))
  have aux : ∃ W, Path H.G.adj w y W ∧ H.soundAt (H.before A k) (H.before B m) W ∧
      (∀ i, W.v i → i ≠ x ∧ i ≠ z ∧ H.base i) := by
    rcases t with cy|g
    · obtain ⟨W,r,inc,c⟩ := minimal_arc (A:=A) (k:=k) (fun _ e n => minimum _ ⟨.inl e,n⟩)
        my (weak (sep_sub s (fun _ e => level_final e) (fun _ e => ⟨_,e⟩))) cy (Ne.symm h) H.used
      refine ⟨_,r,c,fun i m => ⟨?_,?_,.inl (inc _ m)⟩⟩
      · exact fun eq => H.off _ (eq ▸ inc _ m) (pair_ban p)
      exact fun eq => H.off _ (eq ▸ inc _ m) (pair_ban (pair_sym p))
    have ny : y ≠ x := by
      intro eq; subst y; exact nw (pair_unique (pair_sym g) p)
    have nz : y ≠ z := by
      intro eq; subst y; exact other (pair_unique (pair_sym g) (pair_sym p))
    obtain ⟨W,r,c,sub⟩ := pair_block (A:=H.before A k) (B:=H.before B m) g
      (fun a => h (s _ _ (level_final a.1) ⟨_,my.1⟩ (.inr g)).symm) (fun a => my.2 a.2)
    refine ⟨_,r,c,?_⟩
    intro i m
    rcases sub i m with rfl|rfl
    · exact ⟨other,nw,.inr ⟨_,g⟩⟩
    exact ⟨ny,nz,.inr ⟨_,pair_sym g⟩⟩
  obtain ⟨W,r,c,sub⟩ := aux
  have off : Apart U.v W.v := fun _ a b => (d _ a).elim (sub _ b).1 (sub _ b).2.1
  obtain ⟨T,q,o⟩ := combine (reversePath u) r ok c off j (by
    intro i iz _
    refine ⟨?_,fun v => from_base (sub _ v).2.2 iz.1,fresh p na nb iz⟩
    intro m
    rcases d _ m with rfl|rfl
    · exact iz.1.2 (pair_ban p)
    exact iz.1.2 (pair_ban (pair_sym p)))
  exact ⟨_,_,_,my,q,o⟩

theorem second (no : ¬ H.Found A B) (onC : ∀ i, A i → H.C.v i) (start : H.sep A B)
    (p : H.pair x z) (na : ¬ H.finalSet A z) (nb : ¬ H.finalSet B z)
    (w : V n) (other : w ≠ x) (nw : w ≠ z) (j : H.Jump z w)
    (e : H.unit w b) (ne : b ≠ w) :
    ¬ ((H.finalSet A x ∧ H.finalSet B b) ∨ (H.finalSet B x ∧ H.finalSet A b)) := by
  have s := separation no onC start
  have nx : ¬ A x := fun a => H.off _ (onC _ a) (pair_ban p)
  rintro (⟨⟨l,u⟩,v⟩|⟨⟨l,u⟩,v⟩)
  · obtain ⟨_,k,rfl,_,mx,_⟩ := find_min (D:=fun i => i=x) ⟨_,rfl,u⟩
    obtain ⟨_,_,_,my,q,h⟩ := second_path p na nb s mx w other nw j v e ne
    apply no (descend q mx my (sep_sub s (fun _ z => level_final z) (fun _ z => ⟨_,z⟩))
      (sep_sub s (fun _ z => ⟨_,z⟩) (fun _ z => level_final z)) h onC ?_)
    intro z
    have eq := (Nat.add_eq_zero_iff.mp z).1
    subst k; exact (nx mx.1).elim
  obtain ⟨_,_,rfl,_,mx,_⟩ := find_min (D:=fun i => i=x) ⟨_,rfl,u⟩
  obtain ⟨_,_,_,my,q,h⟩ := second_path p nb na (sep_sym s) mx w other nw j v e ne
  exact no (descend (reversePath q) my mx (sep_sub s (fun _ z => level_final z) (fun _ z => ⟨_,z⟩))
    (sep_sub s (fun _ z => ⟨_,z⟩) (fun _ z => level_final z)) (sound_swap h) onC (fun _ => .inr nx))
#print axioms second
end LW.HopOne.Arena
