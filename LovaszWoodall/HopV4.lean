import LovaszWoodall.TwoEdges
namespace LW.Hop
variable {n : Nat} {G : Graph n} {H : System n} {I : Inv n}
  {a b : V n} {P : Trace n} {s : Bool} {i j : Nat}

/- A pivot is chosen on the very piece containing the landing vertex.
   This geometric requirement is added to the v2 cut interface. -/
def CutV4 (G : Graph n) (H : System n) (I : Inv n) :=
  ∀ s i j a b P, State G H I s (i+1) j a b P →
    ∀ v, Interior H (Layer H s i) v → H.next a v →
    ∃ w k U W, H.piece w = H.piece v ∧ k ≤ i ∧ First H s k w ∧ Apart U.v W.v ∧
      ((Path G.adj a w U ∧ Path G.adj v b W ∧ Bypass G U W a v) ∨
       (Path G.adj v w U ∧ Path G.adj a b W ∧ Bypass G U W v a)) ∧
      ∀ T, (Joined G U W a v T ∨ Joined G U W v a T) → Path G.adj w b T → (∀ f, U.e f ∨ W.e f → T.e f) →
        (∀ z, U.v z ∨ W.v z → T.v z) → I s k j w b T

def SeedsOK (H : System n) :=
  (∀ x, H.seed true x → ¬ H.pair (H.piece x)) ∧
  (∀ x y, H.seed true x → H.seed false y → ¬ H.pair (H.piece x) → ¬ Direct H x y)

def Fresh (H : System n) (s : Bool) (a b : V n) :=
  ¬ H.seed (!s) a ∨ ¬ H.seed s b

theorem no_direct_seed (h : SeedsOK H) (x : H.seed true a)
    (y : H.seed false b) : ¬ Direct H a b := h.2 _ _ x y (h.1 _ x)

theorem fresh_initial (h : SeedsOK H) (x : H.seed true a)
    (y : H.seed false b) (bad : Bad H a b) : Fresh H true a b := by
  rcases bad with d|⟨_,_,r,_⟩|⟨_,_,r,_⟩
  · exact (no_direct_seed h x y d).elim
  · exact (h.1 a x r).elim
  · exact Or.inr (fun t => h.1 b t r)

def MinimalBound (H : System n) (m : Nat) :=
  ∀ k, k < m → ¬ Failure H k

theorem pivot_fresh {w v : V n}
    (mn : MinimalBound H (i+1+j)) (u : Interior H (Layer H s i) v)
    (eq : H.piece w = H.piece v) : ¬ H.seed (!s) w := by
  intro seed
  obtain ⟨l,r,hl,hr,el,er,lt,_⟩ := u
  have d : ∃ t, Layer H s i t ∧ Direct H t w := by
    by_cases e : l = w
    · subst w
      exact ⟨r,hr,er.trans eq.symm,fun k => by subst r; omega⟩
    exact ⟨l,hl,el.trans eq.symm,e⟩
  obtain ⟨t,ht,ep,ne⟩ := d
  cases s
  · exact mn (0+i) (by omega) ⟨w,t,0,i,seed,ht,Or.inl ⟨ep.symm,ne.symm⟩,rfl⟩
  · exact mn (i+0) (by omega) ⟨t,w,i,0,ht,seed,Or.inl ⟨ep,ne⟩,rfl⟩

theorem step_v4 (cut : CutV4 G H I) (mn : MinimalBound H (i+1+j))
    (h : State G H I s (i+1) j a b P) :
    ∃ w k T, k ≤ i ∧ State G H I s k j w b T ∧ ¬ H.seed (!s) w := by
  obtain ⟨v,u,e⟩ := origin h.2.1
  obtain ⟨w,k,U,W,eq,l,f,dis,pieces,keep⟩ := cut _ _ _ _ _ _ h v u e
  have fresh := pivot_fresh mn u eq
  rcases pieces with ⟨p,q,r⟩|⟨p,q,r⟩
  · obtain ⟨T,t,m,z,jt⟩ := rotate_keep p q dis r
    exact ⟨w,k,T,l,⟨t,f,h.2.2.1,keep T (Or.inl jt) t m z⟩,fresh⟩
  · obtain ⟨T,t,m,z,jt⟩ := rotate_keep p q dis r
    exact ⟨w,k,T,l,⟨t,f,h.2.2.1,keep T (Or.inr jt) t m z⟩,fresh⟩

theorem descend_v4 (cut : CutV4 G H I) (rev : SymInv I)
    {s : Bool} {i j : Nat} {a b : V n} {P : Trace n}
    (mn : MinimalBound H (i+j)) (h : State G H I s i j a b P)
    (init : i+j = 0 → Fresh H s a b) :
    ∃ x y T, State G H I true 0 0 x y T ∧ Fresh H true x y := by
  cases i with
  | succ i =>
    obtain ⟨w,k,T,l,t,f⟩ := step_v4 cut mn h
    exact descend_v4 cut rev (fun z hz => mn z (by omega)) t (fun _ => Or.inl f)
  | zero =>
    cases j with
    | zero =>
      have ff := init rfl
      cases s
      · exact ⟨b,a,P,⟨reversePath h.1,h.2.2.1,h.2.1,rev _ _ _ _ _ _ h.2.2.2⟩,Or.symm ff⟩
      exact ⟨_,_,_,h,ff⟩
    | succ j =>
      have r : State G H I (!s) (j+1) 0 b a P :=
        ⟨reversePath h.1,h.2.2.1,by simp only [Bool.not_not]; exact h.2.1,
          rev _ _ _ _ _ _ h.2.2.2⟩
      obtain ⟨w,k,T,l,t,f⟩ := step_v4 cut (fun z hz => mn z (by omega)) r
      exact descend_v4 cut rev (fun z hz => mn z (by omega)) t (fun _ => Or.inl f)
termination_by i+j
decreasing_by all_goals omega

theorem failure_path (ok : SeedsOK H) (start : Start G H I)
    (cut : CutV4 G H I) (rev : SymInv I) {k : Nat} (fail : Failure H k) :
    ∃ x y T, State G H I true 0 0 x y T ∧ Fresh H true x y := by
  by_cases h : ∃ l, l < k ∧ Failure H l
  · obtain ⟨l,lt,f⟩ := h
    exact failure_path ok start cut rev f
  have no : MinimalBound H k := fun l t u => h ⟨l,t,u⟩
  obtain ⟨a,b,i,j,p,q,bad,rfl⟩ := fail
  have u : First H true i a :=
    ⟨p,fun l t r => no (l+j) (by omega) ⟨a,b,l,j,r,q,bad,rfl⟩⟩
  have v : First H false j b :=
    ⟨q,fun l t r => no (i+l) (by omega) ⟨a,b,i,l,p,r,bad,rfl⟩⟩
  obtain ⟨P,t⟩ := start a b i j u v bad no
  apply descend_v4 cut rev no t
  intro zero
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i; subst j
  exact fresh_initial ok p q bad
termination_by k

def Payload (ban : Region n) (required extra : Matching n) (P : Trace n) :=
  Apart P.v ban ∧ Through required P ∧
  ∀ e ∈ extra, P.v e.1 ∨ P.v e.2 → P.e e

def NoPath (G : Graph n) (H : System n) (ban : Region n)
    (required extra : Matching n) :=
  ∀ x y T, H.seed true x → H.seed false y → Fresh H true x y →
    Path G.adj x y T → ¬ Payload ban required extra T

/-- The v4 termination argument uses only the path exclusion (3).
    The concrete initialization, cuts and path invariant remain inputs. -/
theorem hopping_v4_of_geometry {ban : Region n} {required extra : Matching n}
    (ok : SeedsOK H) (start : Start G H I) (cut : CutV4 G H I) (rev : SymInv I)
    (keep : ∀ x y T, I true 0 0 x y T →
      H.pair (H.piece x) ∨ Payload ban required extra T)
    (exclude : NoPath G H ban required extra)
    (u : Reached H true a) (v : Reached H false b) : ¬ Bad H a b := by
  intro bad
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := v
  obtain ⟨x,y,T,t,f⟩ := failure_path ok start cut rev (k := i+j) ⟨a,b,i,j,p,q,bad,rfl⟩
  exact exclude x y T t.2.1.1 t.2.2.1.1 f t.1
    ((keep _ _ _ t.2.2.2).resolve_left (ok.1 _ t.2.1.1))

end LW.Hop
