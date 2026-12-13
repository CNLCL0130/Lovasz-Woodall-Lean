import LovaszWoodall.Completion
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {u : Choice G M}
  {C : Trace n} {e : Edge n} {H : Hop.System n} {I : Hop.Inv n}
  {W : Region n} {x y : V n}

/-- The vertices at the two ends of each matched edge on C. -/
def usedEnds (e : Edge n) (L : Matching n) : List (V n) :=
  L.flatMap (fun f => if f=e then [] else [f.1,f.2])

def pairsEnds (L : List (Edge n)) : List (V n) := L.flatMap (fun f => [f.1,f.2])

theorem sum_perm {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem sum_cat (l r : List Nat) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih]; omega

theorem sum_used (u : Choice G M) (R : Region n) (L : Matching n) :
    (L.map (endpointCount u R)).sum = ((usedEnds u.edge L).map (ink R)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [usedEnds,List.flatMap_cons,List.map_cons,List.sum_cons,List.map_append,
      sum_cat] at *
    by_cases eq : i=u.edge
    · simp [endpointCount,eq,ih]
    simp [endpointCount,eq,ih]

theorem sum_pair (R : Region n) (L : Matching n)
    (all : ∀ e ∈ L, R e.1 ∧ R e.2) :
    ((pairsEnds L).map (ink R)).sum = 2*L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have t := ih (fun e m => all _ (List.mem_cons_of_mem _ m))
    have hi := all i (by simp)
    simp only [pairsEnds,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,List.length_cons] at *
    have a : ink R i.1 = 1 := by simp [ink,hi.1]
    have b : ink R i.2 = 1 := by simp [ink,hi.2]
    omega

theorem sum_other (R : Region n) (L : Matching n)
    (all : ∀ e ∈ L, ¬R e.1 ∧ ¬R e.2) :
    ((pairsEnds L).map (ink R)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have t := ih (fun e m => all _ (List.mem_cons_of_mem _ m))
    have hi := all i (by simp)
    simp only [pairsEnds,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons] at *
    have a : ink R i.1 = 0 := by simp [ink,hi.1]
    have b : ink R i.2 = 0 := by simp [ink,hi.2]
    omega

/-- A concrete segment inventory. R and B enumerate the endpoint pairs
    of red and blue segments. No count equality is required. -/
structure Inventory (u : Choice G M) where
  R : Matching n
  B : Matching n
  partition : (usedEnds u.edge M).Perm (pairsEnds R ++ pairsEnds B)
  red : ∀ i ∈ R, u.pr.col.red i.1 ∧ u.pr.col.red i.2
  blue : ∀ i ∈ B, u.pr.col.blue i.1 ∧ u.pr.col.blue i.2
  total : R.length + B.length = score u.cyc M

/-- Frontier vertices separating a nonempty side from a fixed external point.
    The separating list can include the opposite endpoint of the omitted edge. -/
structure Frontier (G : Graph n) (budget : Nat) where
  side : Region n
  source : V n
  target : V n
  border : List (V n)
  small : border.length ≤ budget
  src : side source
  dst : ¬side target
  freeS : source ∉ border
  freeT : target ∉ border
  closed : ∀ i j, side i → G.adj i j → j ∉ border → side j

theorem frontier_bound {k b : Nat} (conn : KConnected G k) (t : Frontier G b) :
    k ≤ b := by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨T,p,avoid⟩ := conn.2 t.border (Nat.lt_of_le_of_lt t.small gt)
    t.source t.target t.freeS t.freeT
  have aux : ∀ {i j U}, Path G.adj i j U → (∀ z, U.v z → z ∉ t.border) →
      t.side i → t.side j := by
    intro i j U r
    induction r with
    | one => exact fun _ s => s
    | join _ q e _ l r =>
      intro h s
      exact r (fun _ hv => h _ (Or.inr hv))
        (t.closed _ _ (l (fun _ hv => h _ (Or.inl hv)) s) e (h _ (Or.inr q.ends.1)))
  exact t.dst (aux p avoid t.src)

theorem ends_of_frontiers (h : Hyp G M) (t : Inventory u)
    (l : Frontier G (2*t.R.length+1)) (r : Frontier G (2*t.B.length+1)) : EqualEnds u := by
  have bl := frontier_bound h.conn l
  have br := frontier_bound h.conn r
  have tot := t.total
  have one := u.single
  have same : t.R.length=t.B.length := by omega
  unfold EqualEnds
  rw [sum_used,sum_used,sum_perm (t.partition.map (ink u.pr.col.red)),
    sum_perm (t.partition.map (ink u.pr.col.blue)),List.map_append,List.map_append,
    sum_cat,sum_cat,sum_pair _ _ t.red,sum_pair _ _ t.blue]
  have left : ∀ i ∈ t.B, ¬u.pr.col.red i.1 ∧ ¬u.pr.col.red i.2 :=
    fun i m => ⟨fun z => u.pr.col.apart _ z (t.blue i m).1,
      fun z => u.pr.col.apart _ z (t.blue i m).2⟩
  have right : ∀ i ∈ t.R, ¬u.pr.col.blue i.1 ∧ ¬u.pr.col.blue i.2 :=
    fun i m => ⟨u.pr.col.apart _ (t.red i m).1,u.pr.col.apart _ (t.red i m).2⟩
  rw [sum_other _ _ left,sum_other _ _ right,same,Nat.zero_add,Nat.add_zero]

/-- The complementary arc for the hopping argument in 4.5 is now derived
    before any appeal to a bridge or a coloring. -/
theorem hop45_arc (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M) (best : Best G M C)
    (miss : ∀ i ∈ M, ¬ C.e i → i=e)
    (off : Apart C.v W) (blockPath : ThroughBlock G H W e)
    (empty : ∀ z, ¬ H.pair (H.piece z))
    (piece : ∀ i j, Hop.Direct H i j → OnSegment G M C i j)
    (start : Hop.Start G H I) (cut : Hop.CutV4 G H I) (rev : Hop.SymInv I)
    (keep : ∀ i j T, I true 0 0 i j T → Apart T.v W ∧ Through (M.filter (· != e)) T)
    (hx : Hop.Reached H true x) (hy : Hop.Reached H false y) : ¬ Hop.Direct H x y := by
  have hit : ∃ g ∈ M, C.e g := by
    apply Classical.byContradiction
    intro no
    have sm := only_one (f:=e) (C:=C) (matching_nd h.mat)
      (fun i mi hi => (no ⟨i,mi,hi⟩).elim)
    have := best.2.2.1
    omega
  obtain ⟨g,mg,cg⟩ := hit
  have cover : ∀ f ∈ M, f=e ∨ f ∈ M.filter (· != e) := by
    intro f mf
    by_cases eq : f=e
    · exact Or.inl eq
    exact Or.inr (by simp [mf,eq])
  refine hop45 mx.1 cover blockPath empty ?_ start cut rev keep hx hy
  intro i j d
  obtain ⟨R,r,s,t⟩ := complement_segment best.1 cg mg (piece i j d) d.2.symm
  refine ⟨_,reversePath r,fun z h => off _ (s z h),?_⟩
  intro f m
  simp at m
  exact t _ m.1 (Classical.byContradiction (fun no => m.2 (miss _ m.1 no)))

def GeometricCuts : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n}, Hyp G M → 3 ≤ M.length →
    Maximal G M → ∀ u : Choice G M, Shortest u →
    ∃ t : Inventory u, Nonempty (Frontier G (2*t.R.length+1)) ∧
      Nonempty (Frontier G (2*t.B.length+1))

theorem balance_from_cuts (input : GeometricCuts) : EndpointBalance := by
  intro n G M h k mx u s
  obtain ⟨t,⟨l⟩,⟨r⟩⟩ := input h k mx u s
  exact ends_of_frontiers h t l r

theorem via_cuts (kawa : Kawarabayashi) (red : RemainingReduction)
    (s : Structure45) (comp : ShortComparison46) (data : GeometricCuts) : LovaszWoodall :=
  result_partial kawa red s comp (balance_from_cuts data)
end LW
