import LovaszWoodall.ExtraCut
namespace LW.HopOne.Arena
variable {n : Nat} {H : Arena n} {a b x y z t v : V n} {A B D : Region n}
  {P Q U W : Trace n} {k m l : Nat} {f g : Edge n}

theorem combine (p : Path H.G.adj a t U) (w : Path H.G.adj v b W)
    (u : H.soundAt A B U) (r : H.soundAt A B W) (dis : Apart U.v W.v) (jump : H.Jump a v)
    (good : ∀ i, H.Touch i a → H.Touch i v → ¬ U.v i ∧ ¬ W.v i ∧ H.allowed A B i) :
    ∃ T, Path H.G.adj t b T ∧ H.soundAt A B T := by
  obtain ⟨T,q,kp,s⟩ := splice p w dis jump good
  refine ⟨_,q,?_,?_,?_⟩
  · intro e me
    rcases u.1 _ me with h|h
    · exact .inl (kp _ (.inl h))
    rcases r.1 _ me with d|d
    · exact .inl (kp _ (.inr d))
    have no : ∀ i, T.v i → ¬ EndOf e i := by
      intro i m
      rcases s i m with z|z|z
      · exact fun a => a.elim (fun k => h.1 (k ▸ z)) (fun k => h.2 (k ▸ z))
      · exact fun a => a.elim (fun k => d.1 (k ▸ z)) (fun k => d.2 (k ▸ z))
      exact avoid_extra z.1 me
    exact .inr ⟨fun z => no _ z (.inl rfl),fun z => no _ z (.inr rfl)⟩
  · intro i m
    exact (s i m).elim (u.2.1 i) (fun h => h.elim (r.2.1 i) And.right)
  rcases u.2.2 with l|l
  · exact .inl (fun _ h => kp _ (.inl (l _ h)))
  rcases r.2.2 with k|k
  · exact .inl (fun _ h => kp _ (.inr (k _ h)))
  exact .inr (fun i m z => (s i m).elim (fun v => l _ v z)
    (fun t => t.elim (fun v => k _ v z) (fun v => v.1.1 z)))

theorem sound_down (h : H.soundAt A B P) (sub : ∀ i, D i → A i) : H.soundAt D B P :=
  ⟨h.1,fun _ m => allowed_down (h.2.1 _ m) sub,h.2.2.imp_left (fun l _ e =>
    l _ (e.imp_right (Or.imp_left (fun j => j.mono sub))))⟩

theorem from_base (h : H.base a) : ¬ H.Out a := by
  rintro ⟨c,b⟩
  rcases h with l|⟨_,e⟩
  · exact c l
  exact b (pair_ban e)

theorem pair_allowed (e : H.pair a b) (l : ¬ (A a ∧ A b)) (r : ¬ (B a ∧ B b)) :
    H.allowed A B a := by
  refine ⟨.inl (.inr ⟨_,e⟩),fun _ t => (t.1.2 (pair_ban e)).elim,?_⟩
  intro i h
  rw [pair_unique h e]
  exact ⟨l,r⟩

theorem pair_block (e : H.pair a b) (l : ¬ (A a ∧ A b)) (r : ¬ (B a ∧ B b)) :
    ∃ Q, Path H.G.adj a b Q ∧ H.soundAt A B Q ∧ ∀ i, Q.v i → i=a ∨ i=b := by
  obtain ⟨f,m,o⟩ := e
  have p : H.pair a b := ⟨_,m,o⟩
  obtain ⟨Q,q,h,s⟩ := matching_path H.mat (H.sub _ m) o
  have sub : ∀ i, Q.v i → i=a ∨ i=b := by
    intro i v
    have z := s _ v
    rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
    · exact z
    exact z.symm
  refine ⟨_,q,⟨?_,?_,.inr ?_⟩,sub⟩
  · intro g mg
    by_cases eq : g=f
    · exact .inl (eq.symm ▸ h)
    exact .inr (avoid_other H.mat (H.sub _ m) (H.sub _ mg) eq s)
  · intro i v
    rcases sub i v with rfl|rfl
    · exact pair_allowed p l r
    exact pair_allowed (pair_sym p) (fun z => l z.symm) (fun z => r z.symm)
  intro i v c
  exact H.off _ c ((sub i v).elim (fun eq => eq.symm ▸ pair_ban p)
    (fun eq => eq.symm ▸ pair_ban (pair_sym p)))

theorem lower_pair (p : Path H.G.adj a b P) (ma : H.exactAt A (k+1) a)
    (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (sound : H.soundAt (H.atLevel A k) (H.before B m) P)
    (hv : H.atLevel A k v) (e : H.pair v t) (ht : H.atLevel A k t) (jump : H.Jump a v) :
    ∃ z l T, l ≤ k ∧ H.exactAt A l z ∧ ¬ H.atLevel B m z ∧
      Path H.G.adj z b T ∧ H.soundAt (H.before A l) (H.before B m) T := by
  obtain ⟨_,l,rfl,le,mt,_⟩ := find_min (D:=fun i => i=t) ⟨_,rfl,ht⟩
  have av : H.active (H.atLevel A k) v := .inr ⟨hv,_,e,ht⟩
  have nt := (clear sep av).2 _ (.inr e)
  obtain ⟨Q,q,h,s⟩ := pair_block (A:=H.before A l) (B:=H.before B m) e
    (fun k => mt.2 k.2) (fun k => nt (before_atLevel k.2))
  have sub : ∀ i, H.before A l i → H.atLevel A k i := fun _ z => atLevel_mono le (before_atLevel z)
  have d : Apart P.v Q.v := by
    intro i m z
    rcases s i z with rfl|rfl
    · exact ((sound.2.1 _ m).2.2 _ e).1 ⟨hv,ht⟩
    exact ((sound.2.1 _ m).2.2 _ (pair_sym e)).1 ⟨ht,hv⟩
  have j : H.Jump v a := jump.elim (fun e => .inl (H.G.sym e))
    (fun ⟨i,u,w⟩ => .inr ⟨i,w,u⟩)
  obtain ⟨T,t',ok⟩ := combine q p h (sound_down sound sub) d.symm j (by
    intro i iv ia
    refine ⟨?_,fun z => ((sound.2.1 _ z).2.1 _ iv).1 av,clean_jump ma sep av le ia iv⟩
    intro z
    rcases s i z with rfl|rfl
    · exact iv.1.2 (pair_ban e)
    exact iv.1.2 (pair_ban (pair_sym e)))
  exact ⟨_,_,_,le,mt,nt,t',ok⟩

theorem sound_cycle (sub : ∀ i, P.v i → H.C.v i)
    (all : ∀ e, Protect H.G H.M H.C A B e → P.e e) : H.soundAt A B P :=
  ⟨fun _ m => .inr ⟨fun z => H.off _ (sub _ z) (H.out _ m).1,
    fun z => H.off _ (sub _ z) (H.out _ m).2⟩,fun _ m => allowed_cyc (sub _ m),.inl all⟩

theorem lower_separate (p : Path H.G.adj a b P) (ma : H.exactAt A (k+1) a)
    (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (sound : H.soundAt (H.atLevel A k) (H.before B m) P)
    (hv : H.mid (H.atLevel A k) v) (jump : H.Jump a v) (dis : Apart P.v H.C.v) :
    ∃ t l T, l ≤ k ∧ H.exactAt A l t ∧ ¬ H.atLevel B m t ∧
      Path H.G.adj t b T ∧ H.soundAt (H.before A l) (H.before B m) T := by
  obtain ⟨f,mf,e⟩ := H.used
  obtain ⟨Q,q,eq⟩ := openEdge H.cy e
  have intact : Intact H.G H.M H.C (H.atLevel A k) Q := by
    intro g z
    have k := z.street.1
    rw [eq] at k
    exact Or.resolve_right k (fun o => z.street.2 _ mf
      (o.elim (fun t => .inl ⟨t.1.symm,t.2.symm⟩) (fun t => .inr ⟨t.2.symm,t.1.symm⟩)))
  obtain ⟨t,l,L,W,le,mt,nt,u,w,d,s,keep⟩ := pivot q hv sep intact
  have inc : ∀ i, H.before A l i → H.atLevel A k i := fun _ z => atLevel_mono le (before_atLevel z)
  have arm := (reversePath u).join (reversePath w) (H.mat.1 _ mf) d
  have sub : ∀ i, (glue L W f.1 f.2).v i → H.C.v i := by
    rw [eq]; exact s
  have guard : H.soundAt (H.before A l) (H.before B m) (glue L W f.1 f.2) := by
    apply sound_cycle sub
    intro i h
    have ci : H.C.e i := h.elim And.right (fun z => z.elim (fun t => t.street.1) (fun t => t.street.1))
    rw [eq] at ci
    rcases (show Q.e i ∨ Same i f.1 f.2 from ci) with r|r
    · exact (keep _ (.inr h) r).imp_right Or.inl
    exact .inr (.inr r)
  have j : H.Jump v a := jump.elim (fun e => .inl (H.G.sym e))
    (fun ⟨i,u,w⟩ => .inr ⟨i,w,u⟩)
  obtain ⟨T,t',ok⟩ := combine (reversePath arm) p guard (sound_down sound inc)
    (fun _ m h => dis _ h (sub _ m)) j (by
      intro i iv ia
      exact ⟨fun z => iv.1.1 (sub _ z),fun z => ((sound.2.1 _ z).2.1 _ iv).1 (.inl hv),
        clean_jump ma sep (.inl hv) le ia iv⟩)
  exact ⟨_,_,_,le,mt,nt,t',ok⟩

theorem lower (p : Path H.G.adj a b P) (ma : H.exactAt A (k+1) a)
    (sep : H.sep (H.atLevel A k) (H.atLevel B m))
    (sound : H.soundAt (H.atLevel A k) (H.before B m) P) :
    ∃ t l T, l ≤ k ∧ H.exactAt A l t ∧ ¬ H.atLevel B m t ∧
      Path H.G.adj t b T ∧ H.soundAt (H.before A l) (H.before B m) T := by
  obtain ⟨_,v,hv,j⟩ := Or.resolve_left ma.1 ma.2
  rcases hv with h|⟨l,_,e,r⟩
  · exact sound.2.2.elim (lower_used p ma sep sound v h j) (lower_separate p ma sep sound h j)
  exact lower_pair p ma sep sound l e r j
end LW.HopOne.Arena
