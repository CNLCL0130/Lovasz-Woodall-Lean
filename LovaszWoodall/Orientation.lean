import LovaszWoodall.Runs
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C : Trace n} {f : Edge n}
  {u : Choice G M} {a b : V n}

def Orient (σ : Edge n → Edge n) := ∀ e, σ e = e ∨ σ e = e.swap
variable {σ : Edge n → Edge n}

theorem Orient.minus (o : Orient σ) (G : Graph n) (M : Matching n) :
    Minus G (M.map σ) = Minus G M := by
  funext x y
  apply propext
  have eq : ∀ e, Same (σ e) x y ↔ Same e x y := by
    intro e
    rcases o e with h|h
    · rw [h]
    rw [h]; simp only [Same,Prod.fst_swap,Prod.snd_swap,and_comm,or_comm]
  simp only [Minus,List.forall_mem_map,eq]

theorem Orient.hyp (o : Orient σ) (h : Hyp G M) : Hyp G (M.map σ) := by
  refine ⟨by simpa using h.pos,by simpa using h.conn,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp he
    rcases o g with r|r
    · rw [r]; exact h.mat.1 _ mg
    · rw [r]; exact G.sym (h.mat.1 _ mg)
  · rw [List.pairwise_map]
    apply h.mat.2.imp
    intro i j d
    rcases o i with r|r <;> rcases o j with t|t <;>
      rw [r,t] <;> (try simp only [Prod.fst_swap,Prod.snd_swap]) <;>
      exact ⟨by simp_all,by simp_all,by simp_all,by simp_all⟩
  · rw [o.minus,List.length_map]; exact h.parity

theorem Orient.edge (o : Orient σ) (c : Cycle G.adj C) (e : Edge n) :
    C.e (σ e) ↔ C.e e := by
  rcases o e with h|h
  · rw [h]
  rw [h]
  exact ⟨fun t => reverse_cycle c (x := e.2) (y := e.1) t,
    fun t => reverse_cycle c (x := e.1) (y := e.2) t⟩

theorem Orient.good (o : Orient σ) (c : Cycle G.adj C) (M : Matching n) :
    Good (M.map σ) C ↔ Good M C := by
  unfold Good
  rw [List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rw [o.edge c]
  rcases o e with h|h
  · rw [h]
  · rw [h]; simp only [Prod.fst_swap,Prod.snd_swap,and_comm]

theorem Orient.scoreEq (o : Orient σ) (c : Cycle G.adj C) (M : Matching n) :
    score C (M.map σ) = score C M := by
  induction M with
  | nil => rfl
  | cons f L ih =>
    rw [List.map_cons,score,score,ih]
    by_cases t : C.e f
    · rw [if_pos t,if_pos ((o.edge c _).mpr t)]
    · rw [if_neg t,if_neg (fun k => t ((o.edge c _).mp k))]

def Orient.choice (o : Orient σ) (u : Choice G M) (fix : σ u.edge = u.edge) :
    Choice G (M.map σ) where
  cyc := u.cyc
  edge := u.edge
  best := by
    refine ⟨u.best.1,(o.good u.best.1 _).mpr u.best.2.1,?_,?_⟩
    · rw [List.length_map,o.scoreEq u.best.1]; exact u.best.2.2.1
    · intro D cy gd
      rw [o.scoreEq cy,o.scoreEq u.best.1]
      exact u.best.2.2.2 _ cy ((o.good cy _).mp gd)
  single := by rw [List.length_map,o.scoreEq u.best.1]; exact u.single
  inside := List.mem_map.mpr ⟨_,u.inside,fix⟩
  missed := u.missed
  pr := by
    refine ⟨u.pr.col,by rw [o.scoreEq u.best.1]; exact u.pr.balance,?_,?_,?_,?_,
      u.pr.redNeighbors,u.pr.blueNeighbors,u.pr.bridge⟩
    · simp only [Attach,OnSegment,o.minus]; exact u.pr.redSeg
    · simp only [Attach,OnSegment,o.minus]; exact u.pr.blueSeg
    · simp only [TwoAttachments,OnSegment,o.minus]; exact u.pr.redTwo
    · simp only [TwoAttachments,OnSegment,o.minus]; exact u.pr.blueTwo

theorem Orient.short (o : Orient σ) (fix : σ u.edge = u.edge) (s : Shortest u) :
    Shortest (o.choice u fix) := by
  intro E c gd k
  rw [List.length_map,o.scoreEq c] at k
  exact s _ c ((o.good c _).mp gd) k

/-- 4.8 for an arbitrary stored orientation of the matching.
    a,b are the two ends of f in color order. -/
theorem switch_any (h : Hyp G M) (k : 3 ≤ M.length) (s : Shortest u)
    (m : f ∈ M) (seen : u.cyc.e f) (o : Same f a b)
    (red : u.pr.col.red a) (blue : u.pr.col.blue b) :
    G.adj u.edge.1 a ∧ G.adj u.edge.2 b ∧
    ∃ x y D, u.cyc.e (a,x) ∧ u.cyc.e (b,y) ∧ x ≠ b ∧ y ≠ a ∧
      G.adj u.edge.1 x ∧ G.adj u.edge.2 y ∧ Cycle G.adj D ∧ Good M D ∧
      ¬D.e f ∧ score D M + 1 = M.length ∧ D.size = u.cyc.size ∧
      (∀ z, D.v z ↔ (u.cyc.v z ∧ z ≠ a ∧ z ≠ b) ∨ z = u.edge.1 ∨ z = u.edge.2) ∧
      (∀ i j, u.cyc.e (i,j) → i ≠ a → j ≠ a → i ≠ b → j ≠ b → D.e (i,j)) ∧
      D.e (x,u.edge.1) ∧ D.e (u.edge.1,u.edge.2) ∧ D.e (u.edge.2,y) := by
  let σ : Edge n → Edge n := fun e => if e = f then (a,b) else e
  have orient : Orient σ := by
    intro e
    unfold σ
    split
    · subst e
      rcases o with ⟨l,r⟩|⟨l,r⟩
      · exact Or.inl (Prod.ext l.symm r.symm)
      exact Or.inr (Prod.ext r.symm l.symm)
    · exact Or.inl rfl
  have sf : σ f = (a,b) := by simp [σ]
  have fix : σ u.edge = u.edge :=
    if_neg (fun (he : u.edge = f) => u.missed (he.symm ▸ seen))
  let v := orient.choice u fix
  have mv : MixedAt v (a,b) := ⟨List.mem_map.mpr ⟨_,m,sf⟩,
    sf ▸ ((orient.edge u.best.1 _).mpr seen),red,blue⟩
  obtain ⟨r,exactR,ea,eb,ex,ey,cy,gd,miss,one,sz,_⟩ :=
    lemma48 (orient.hyp h) (by simpa using k) (orient.short fix s) mv
  rw [orient.scoreEq cy,List.length_map] at one
  obtain ⟨ax,by',nx,ny,part,ed,_⟩ := exactR
  refine ⟨ea,eb,r.x,r.y,r.newCycle,ax,by',nx,ny,ex,ey,cy,
    (orient.good cy M).mp gd,fun z => miss (Eq.mp (congrArg r.newCycle.e sf) ((orient.edge cy f).mpr z)),one,sz,?_,?_,?_⟩
  · intro z
    change (r.P.v z ∨ z=u.edge.1 ∨ z=u.edge.2) ↔ _
    apply or_congr _ Iff.rfl
    exact ⟨fun t => ⟨r.part z t,fun e => r.excludes.1 (e ▸ t),
      fun e => r.excludes.2 (e ▸ t)⟩,fun t => part z t.1 t.2.1 t.2.2⟩
  · exact fun i j he l m n p => Or.inl (Or.inl (ed i j he l m n p))
  · obtain ⟨sx,ty,_⟩ := switch48 (orient.hyp h) (orient.short fix s) r
    rw [← sx,← ty]
    exact ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
      Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))),
      Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
end LW
