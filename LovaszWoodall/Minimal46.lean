import LovaszWoodall.Swap46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v : V n} {P U W : Trace n}
  {d : Strip S g x y}

theorem Strip.lower (d : Strip S g x y) (min : FixedMin S.G S.M S.f S.C)
    (l : Path S.G.adj g.1 u U) (r : Path S.G.adj g.2 v W)
    (ls : ∀ i, U.v i → d.l.U.v i) (rs : ∀ i, W.v i → d.r.U.v i)
    (p : Path S.G.adj a b P) (sub : ∀ i, P.v i → d.P.v i)
    (e : S.G.adj u a) (h : S.G.adj v b)
    (keep : ∀ i ∈ S.M, d.P.e i → P.e i) : S.C.size ≤ U.size + W.size + P.size := by
  have sep : Apart U.v W.v := fun _ i j => d.dis _ (ls _ i) (rs _ j)
  have q := (reversePath l).join r (S.h.mat.1 _ d.mg) sep
  have off : Apart (glue U W g.1 g.2).v P.v := fun _ i j =>
    Or.elim i (fun k => d.left _ (ls _ k) (sub _ j)) (fun k => d.right _ (rs _ k) (sub _ j))
  let C := close (glue (glue U W g.1 g.2) P v b) u a
  have cy : Cycle S.G.adj C := by
    refine ⟨_,_,_,q.join (reversePath p) h off,S.G.sym e,?_,rfl⟩
    have := l.size_pos; have := r.size_pos; have := p.size_pos
    simp only [glue]; omega
  have inc : ∀ i, C.v i → S.C.v i := by
    intro i m
    rcases (show (U.v i ∨ W.v i) ∨ P.v i from m) with (k|k)|k
    · exact d.l.sub _ (ls _ k)
    · exact d.r.sub _ (rs _ k)
    exact d.sub _ (sub _ k)
  have z := (S.o.2.1 _ S.mf).resolve_left S.o.2.2.1
  have o : ¬ C.v S.f.1 ∧ ¬ C.v S.f.2 := ⟨fun m => z.1 (inc _ m),fun m => z.2 (inc _ m)⟩
  have kt : ∀ i ∈ S.M, i ≠ S.f → C.e i := by
    intro i m nf
    by_cases t : i=g
    · subst i; exact .inl (.inl (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    exact .inl (.inr (.inl (keep _ m (d.kept _ m t nf))))
  exact min C (rebase (S:=S) S.mf cy o kt).2

theorem Strip.left_short (d : Strip S g x y) (min : FixedMin S.G S.M S.f S.C)
    (e : S.G.adj g.1 x) : g.1=d.l.w := by
  have t := d.lower min (.one _) d.r.p (fun i m => (show i=g.1 from m).symm ▸ d.l.p.ends.1)
    (fun _ m => m) d.p (fun _ m => m) e (cy_adj S.o.1 d.r.link) (fun _ _ h => h)
  have := d.size
  simp only [point] at t
  exact d.l.p.short (by omega)

theorem Strip.right_short (d : Strip S g x y) (min : FixedMin S.G S.M S.f S.C)
    (e : S.G.adj g.2 y) : g.2=d.r.w := by
  have t := d.lower min d.l.p (.one _) (fun _ m => m)
    (fun i m => (show i=g.2 from m).symm ▸ d.r.p.ends.1)
    d.p (fun _ m => m) (cy_adj S.o.1 d.l.link) e (fun _ _ h => h)
  have := d.size
  simp only [point] at t
  exact d.r.p.short (by omega)

theorem adjacent_mark (da : S.D a) (m : S.marks a x) : S.G.adj a x := by
  obtain ⟨L,T,t⟩ := select_tight S
  by_cases h : S.inside a x
  · have z := t.size _ da
    have := S.one; have := S.two; have := S.k
    have ne : x ≠ a := fun e => S.core.1.off _ da (e ▸ marked m)
    exact S.G.sym (saturate da (by omega) x (.inr (.inl h)) a (.inl rfl) ne)
  exact t.adj da ⟨m,h⟩

theorem gap_in_core (l : Gap S.G S.M P u x) (o : Apart l.U.v S.C.v)
    (du : S.D u) (dv : S.D v) (ne : u ≠ v) (nv : ¬ l.U.v v)
    (cx : S.C.v x) (e : S.G.adj l.w x) (short : S.G.adj u x → u=l.w) : S.D l.w := by
  by_cases h : S.D l.w
  · exact h
  obtain ⟨L,T,t⟩ := select_tight S
  have step : ∀ i j, l.U.v i → l.U.v j → S.G.adj i j → S.D i → S.D j ∨ S.area i j := by
    intro i j _ m a _
    rcases S.near a with d|r|k
    · exact .inl d
    · exact (o _ m (marked r.1)).elim
    exact .inr k
  have small : (enum S.D).length=2 := by
    have := S.two
    apply Classical.byContradiction
    intro no
    exact h (carry (B:=S.D) l.p (fun _ m => m) du (fun i j s z e d =>
      (step _ _ s z e d).resolve_right (fun m => t.empty (by omega) d m)))
  have pair : ∀ i, S.D i → i=u ∨ i=v := by
    have p := perm_of_inclusion (L:=[u,v]) (R:=enum S.D)
      (by simp [ne]) (by simp [du,dv]) (by simp [small])
    exact fun i m => by simpa using p.mem_iff.mpr (mem.mpr m)
  have w : l.w=u ∨ S.area u l.w := by
    apply carry (B:=fun i => i=u ∨ S.area u i) l.p (fun _ m => m) (.inl rfl)
    rintro i j s z a (rfl|m)
    · exact (step _ _ s z a du).imp_left (fun d => (pair _ d).resolve_right (fun eq => nv (eq ▸ z)))
    rcases loc du m a with e|r|k
    · exact .inl e
    · exact (o _ z (marked r.1)).elim
    exact .inr k
  have ar := w.resolve_left (fun k => h (k.symm ▸ du))
  have m : S.marks u x := by
    rcases loc du ar e with eq|r|k
    · exact (S.core.1.off _ du (eq ▸ cx)).elim
    · exact r.1
    rcases k with wing|mid|⟨_,_,c⟩
    · exact (wing.1.1 cx).elim
    · exact init ⟨cx,.inl (S.G.sym (saturate du (by have := t.size _ du; have := S.one; have := S.k; omega)
        x (.inr (.inl mid)) u (.inl rfl) (fun eq => S.core.1.off _ du (eq ▸ cx))))⟩
    exact (c.1.1 cx).elim
  exact (short (adjacent_mark du m)) ▸ du

theorem Swap.ends (r : Swap d a b) (min : FixedMin S.G S.M S.f S.C) :
    r.E d.l.w ∧ r.E d.r.w := by
  have ne : g.1 ≠ g.2 := fun e => S.G.ir _ (e ▸ S.h.mat.1 _ d.mg)
  exact ⟨gap_in_core (S:=r.scene) d.l r.off_left r.core.1.left r.core.1.right ne
    (fun m => d.dis _ m d.r.p.ends.1) (.inl d.p.ends.1) (cy_adj S.o.1 d.l.link) (d.left_short min),
    gap_in_core (S:=r.scene) d.r r.off_right r.core.1.right r.core.1.left ne.symm
    (d.dis _ d.l.p.ends.1) (.inl d.p.ends.2) (cy_adj S.o.1 d.r.link) (d.right_short min)⟩

theorem Strip.hit (d : Strip S g x y) : ∃ f ∈ S.M, d.P.e f := by
  apply Classical.byContradiction
  intro no
  have le : score S.C S.M ≤ 1 := by
    apply only_one (f:=g) (matching_nd S.h.mat)
    intro i m e
    apply Classical.byContradiction
    intro ne
    exact no ⟨i,m,d.kept _ m ne (fun eq => S.o.2.2.1 (eq ▸ e))⟩
  have := S.k; have := S.one; omega

theorem Strip.chord_left (d : Strip S g x y) (min : FixedMin S.G S.M S.f S.C)
    (e : S.G.adj d.l.w u) (w : WalkIn S.M d.P x u) : u=x := by
  obtain ⟨i,m,h⟩ := d.hit
  obtain ⟨T,t,sub,_,k,_,_,_,dec⟩ := shave d.p w m h
  have l := d.lower min d.l.p d.r.p (fun _ m => m) (fun _ m => m)
    t sub e (cy_adj S.o.1 d.r.link) k
  have := d.size
  exact Classical.byContradiction fun ne => by have := (dec ne).2.1; omega

theorem Strip.chord_right (d : Strip S g x y) (min : FixedMin S.G S.M S.f S.C)
    (e : S.G.adj d.r.w u) (w : WalkIn S.M d.P y u) : u=y := by
  obtain ⟨i,m,h⟩ := d.hit
  obtain ⟨T,t,sub,_,k,_,_,_,dec⟩ := shave (reversePath d.p) w m h
  have l := d.lower min d.l.p d.r.p (fun _ m => m) (fun _ m => m)
    (reversePath t) sub (cy_adj S.o.1 d.l.link) e k
  have := d.size
  exact Classical.byContradiction fun ne => by have := (dec ne).2.1; omega
end LW.Block.Scene
