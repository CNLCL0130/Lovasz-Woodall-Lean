import LovaszWoodall.Wings
namespace LW.Block.Scene
open HopOne
variable {n : Nat} {S : Scene n} {a b x y z : V n} {g : Edge n}

theorem not_core (m : S.area a x) : ¬ S.D x := by
  rcases m with w|i|⟨_,_,t⟩
  · exact w.1.2
  · exact fun d => S.core.1.off _ d (Board.mid_cyc i)
  exact fun d => t.1.2 (.inl d)

theorem disjoint : Apart (S.area a) (S.rim a) := by
  rintro i (w|u|⟨v,_,h⟩) ⟨m,t⟩
  · exact w.1.1 (marked m)
  · exact t u
  exact h.1.1 (marked m)

theorem free_mid (m : S.inside a x) (e : S.C.e (x,y)) : Free S.M x y := by
  obtain ⟨i,j,ne,l,r⟩ := m
  obtain ⟨P,p,eq⟩ := openEdge S.o.1 e
  change Path S.G.adj x y P at p
  change S.C=close P x y at eq
  have prop : ∀ i, Street S.M S.C (x,i) → P.e (x,i) ∨ i=y := by
    intro i h
    have hit := h.1
    rw [eq] at hit
    rcases (show P.e (x,i) ∨ (x=x ∧ i=y) ∨ (x=y ∧ i=x) from hit) with h|h|h
    · exact .inl h
    · exact .inr h.2
    exact .inr (h.2.trans h.1)
  rcases prop _ l.street with h|h
  · rcases prop _ r.street with t|t
    · exact (ne (path_unique p h t)).elim
    exact t ▸ r.street.2
  exact h ▸ l.street.2

theorem away (mg : g ∈ S.M) : ¬ S.area a g.1 ∧ ¬ S.area a g.2 := by
  by_cases e : S.C.e g
  · have inc := S.o.1.inc e
    have aux : ∀ i j, S.C.v i → S.C.e (i,j) → Same g i j → ¬ S.area a i := by
      rintro i j m t o (w|u|⟨v,_,h⟩)
      · exact w.1.1 m
      · exact free_mid u t g mg o
      exact h.1.1 m
    exact ⟨aux _ _ inc.1 e (.inl ⟨rfl,rfl⟩),
      aux _ _ inc.2 (reverse_cycle S.o.1 (show S.C.e (g.1,g.2) from e)) (.inr ⟨rfl,rfl⟩)⟩
  have eq := S.o.2.2.2 g mg e
  subst g
  exact ⟨fun m => not_core m S.core.1.left,fun m => not_core m S.core.1.right⟩

theorem classify (m : S.marks a x) : S.rim a x ∨ S.area a x := by
  by_cases u : S.inside a x
  · exact .inr (.inr (.inl u))
  exact .inl ⟨m,u⟩

theorem near (S : Scene n) (e : S.G.adj a y) : S.D y ∨ S.rim a y ∨ S.area a y := by
  by_cases d : S.D y
  · exact .inl d
  by_cases c : S.C.v y
  · exact .inr (classify (init ⟨c,.inl e⟩))
  exact .inr (.inr (.inl (Board.touch_near (H:=S.aux) ⟨c,d⟩ (S.G.sym e))))

theorem out_closed (o : S.board.Out x) (e : S.G.adj x y) (ny : ¬ S.C.v y) :
    S.board.Out y := by
  refine ⟨ny,?_⟩
  have dx : ¬ S.D x := fun h => o.2 (.inl h)
  rintro (d|⟨b,db,w⟩)
  · exact o.2 (.inr ⟨y,d,Board.touch_near (H:=S.aux) ⟨o.1,dx⟩ e⟩)
  exact o.2 (.inr ⟨b,db,Board.touch_extend w ⟨o.1,dx⟩ e⟩)

theorem loc (da : S.D a) (m : S.area a x) (e : S.G.adj x y) :
    y=a ∨ S.rim a y ∨ S.area a y := by
  rcases m with w|i|⟨z,i,t⟩
  · by_cases c : S.C.v y
    · exact .inr (classify (init ⟨c,.inr ⟨_,w,e⟩⟩))
    by_cases d : S.D y
    · left
      apply Classical.byContradiction
      intro ne
      exact distinct d da ne _ (Board.touch_near (H:=S.aux) w.1 e) w
    exact .inr (.inr (.inl (Board.touch_extend w ⟨c,d⟩ (S.G.sym e))))
  · have cx : S.C.v x := Board.mid_cyc i
    by_cases cy : S.C.v y
    · exact .inr (classify (Board.closed (H:=S.board) cy (.inl (S.G.sym e)) i))
    by_cases h : S.whole y
    · rcases h with d|⟨b,db,u⟩
      · exact .inl (exclude da d i (init ⟨cx,.inl (S.G.sym e)⟩))
      have ba := exclude da db i (init ⟨cx,.inr ⟨_,u,S.G.sym e⟩⟩)
      exact .inr (.inr (.inl (ba ▸ u)))
    exact .inr (.inr (.inr (.inr ⟨_,i,Board.touch_near ⟨cy,h⟩ (S.G.sym e)⟩)))
  by_cases cy : S.C.v y
  · exact .inr (classify (Board.closed (H:=S.board) cy
      (.inr ⟨x,Board.touch_near t.1 e,t⟩) i))
  exact .inr (.inr (.inr (.inr ⟨_,i,Board.touch_extend t (out_closed t.1 e cy) (S.G.sym e)⟩)))

theorem saturate (da : S.D a) (size : (enum (S.rim a)).length + 1 ≤ S.M.length) :
    ∀ i, S.area a i → ∀ j, j=a ∨ S.rim a j ∨ S.area a j → i ≠ j → S.G.adj i j := by
  have bd : Fan.Boundary S.G (S.area a) (a::enum (S.rim a)) := by
    constructor
    · intro i u m
      rcases List.mem_cons.mp u with rfl|l
      · exact not_core m da
      exact disjoint i m (mem.mp l)
    intro i m j e h
    simp only [List.mem_cons,mem]
    exact (loc da m e).imp_right (fun l => l.resolve_right h)
  intro i m j e d
  apply Fan.saturation S.h S.mx (by simpa using size : (a::enum (S.rim a)).length ≤ S.M.length)
    bd (fun _ mg => away mg) m _ d
  simp only [List.mem_cons,mem,or_assoc]
  exact e
end LW.Block.Scene
