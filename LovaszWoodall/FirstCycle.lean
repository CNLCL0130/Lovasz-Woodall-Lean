import LovaszWoodall.FirstPair
namespace LW.Multi
open Block Classical
variable {n : Nat} {H : Net n} {G : Graph n} {M : Matching n} {P Q : Trace n} {a b x y : V n}

def Positive (G : Graph n) (M : Matching n) :=
  ∃ C, Cycle G.adj C ∧ Good M C ∧ ∃ f ∈ M, C.e f

theorem close_good (p : Path G.adj a b P) (e : G.adj b a) (g : Good M P)
    (l : 3 ≤ P.size) (z : SupportedBy M b) : Positive G M := by
  obtain ⟨f,m,t⟩ := z
  have k := (g f m).resolve_right (fun v => t.elim (fun h => v.1 (h ▸ p.ends.2))
    (fun h => v.2 (h ▸ p.ends.2)))
  exact ⟨_,⟨_,_,_,p,e,l,rfl⟩,fun _ u => (g _ u).imp_left Or.inl,_,m,.inl k⟩

theorem Net.direct_cycle (p : Path H.G.adj a b P) (g : Good H.N P)
    (e : H.G.adj b a) (z : H.Z b) (no : ¬ H.D a b) : Positive H.G H.N := by
  apply close_good p e g _ z
  obtain ⟨f,m,t⟩ := z
  have k := (g f m).resolve_right (fun v => t.elim (fun h => v.1 (h ▸ p.ends.2))
    (fun h => v.2 (h ▸ p.ends.2)))
  obtain ⟨x,y,U,W,o,u,w,_,rfl⟩ := splitEdge p k
  have := u.size_pos; have := w.size_pos
  change 3 ≤ U.size + W.size
  apply Classical.byContradiction; intro n
  have l := u.short (by omega)
  have r := w.short (by omega)
  exact no ⟨_,m,l.symm ▸ r ▸ o⟩

theorem Net.close_out (p : Path H.G.adj a b P) (g : Good H.N P) (z : H.Z b)
    (q : Path H.G.adj x y Q) (sub : ∀ i, Q.v i → H.Out i)
    (d : Apart Q.v P.v) (e : H.G.adj b x) (t : H.G.adj y a) : Positive H.G H.N := by
  have h : Good H.N Q := fun _ m => .inr
    ⟨fun v => H.free _ (sub _ v) ⟨_,m,.inl rfl⟩,fun v => H.free _ (sub _ v) ⟨_,m,.inr rfl⟩⟩
  exact Net.direct_cycle (H:=H) (q.join p t d) (glue_good h g _ _) e z
    (fun o => H.free _ (sub _ q.ends.1) (dz o))

theorem Net.jump_cycle (p : Path H.G.adj a b P) (g : Good H.N P)
    (e : H.Jump a b) (z : H.Z b) (no : ¬ H.D a b) : Positive H.G H.N := by
  rcases e with t|⟨i,l,r⟩
  · exact direct_cycle p g (H.G.sym t) z no
  by_cases d : Apart (fun j => H.Touch j b) P.v
  · obtain ⟨_,_,_,q,u,v,h⟩ := touch_path r l
    exact close_out p g z q (fun _ m => (h _ m).1.1) (fun _ m => d _ (h _ m).1) u v
  obtain ⟨j,m,h⟩ : ∃ j, P.v j ∧ H.Touch j b :=
    Classical.byContradiction (fun n => d (fun _ l r => n ⟨_,r,l⟩))
  obtain ⟨u,v,W,_,t,uv,w,k,sep,_⟩ := last_contact p g (A:=fun j => H.Touch j b)
    (fun _ _ v => H.free _ v.1) m h (fun t => edge_out z t.1)
  obtain ⟨o,_,L,q,e⟩ := t
  have all : ∀ j, L.v j → H.Touch j b := by
    intro j v
    obtain ⟨_,_,p,r,_⟩ := fork q v
    exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _ => h.2.2) p o,_,_,reversePath r,e⟩
  exact close_out w k z ((reversePath q).mono (fun _ _ e => e.1))
    (fun _ m => (all _ m).1) (fun _ m => sep _ (all _ m)) (H.G.sym e) uv

theorem first_cycle (h : Hyp G M) (k : 2 ≤ M.length) : Positive G M := by
  let H : Net n := ⟨G,M,fun i => ¬ SupportedBy M i,h.mat,fun _ m => m⟩
  obtain ⟨x,y,⟨_,p⟩,j,ne⟩ := Net.nonmate (H:=H) h.conn k (fun _ e => Classical.byContradiction e)
  obtain ⟨_,q,g,_⟩ := Net.lift_alt p
  exact H.jump_cycle q g j (Net.node.mp (Pool.adj_node ⟨_,p⟩)) ne

theorem first_best (h : Hyp G M) (k : 2 ≤ M.length) :
    ∃ C, Cycle G.adj C ∧ Good M C ∧ (∃ f ∈ M, C.e f) ∧
      ∀ D, Cycle G.adj D → Good M D → score D M ≤ score C M := by
  obtain ⟨C,p,g,f,m,e⟩ := first_cycle h k
  obtain ⟨D,⟨q,u⟩,opt⟩ := attain (fun T => Cycle G.adj T ∧ Good M T)
    (fun T => score T M) M.length (fun _ _ => count_le _ _) ⟨C,p,g⟩
  refine ⟨D,q,u,?_,fun _ c s => opt _ ⟨c,s⟩⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨le,t⟩ := score_mono (C:=D) (D:=C) (M:=M) (fun i l k => (no ⟨i,l,k⟩).elim)
  exact no ⟨_,m,t (Nat.le_antisymm le (opt _ ⟨p,g⟩)) _ m e⟩
#print axioms first_best
end LW.Multi
