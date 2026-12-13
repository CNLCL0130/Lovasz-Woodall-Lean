import LovaszWoodall.V4
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {a b c d x y : V n}
  {P Q C : Trace n} {f : Edge n}

theorem glue_assoc (A B D : Trace n) (u v w z : V n) :
    glue (glue A B u v) D w z = glue A (glue B D w z) u v := by
  unfold glue
  congr 1
  · funext i; exact propext or_assoc
  · funext i; simp only [or_assoc,or_left_comm,or_comm]
  · exact Nat.add_assoc _ _ _

theorem peel (h : Path G.adj a b P) :
    (a = b ∧ P = point a) ∨
    ∃ z T, Path G.adj z b T ∧ G.adj a z ∧ ¬ T.v a ∧ P = glue (point a) T a z := by
  induction h with
  | one => exact Or.inl ⟨rfl,rfl⟩
  | @join a b c d P Q p q e dis i _ =>
    right
    rcases i with ⟨rfl,rfl⟩|⟨z,T,t,az,na,rfl⟩
    · exact ⟨_,_,q,e,dis _ rfl,rfl⟩
    · have sep : Apart T.v Q.v := fun x u => dis x (Or.inr u)
      exact ⟨_,_,t.join q e sep,az,fun h => Or.elim h na (dis _ (Or.inl rfl)),
        glue_assoc _ _ _ _ _ _ _⟩

theorem splitEdge (p : Path G.adj a b P) (e : P.e f) :
    ∃ x y U W, Same f x y ∧ Path G.adj a x U ∧ Path G.adj y b W ∧
      Apart U.v W.v ∧ P = glue U W x y := by
  induction p with
  | one => exact False.elim e
  | @join a b c d P Q p q bc dis i j =>
    change P.e f ∨ Q.e f ∨ Same f b c at e
    rcases e with e|e|e
    · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩ := i e
      have r : Apart W.v Q.v := fun z h => dis z (Or.inr h)
      exact ⟨_,_,_,_,o,u,w.join q bc r,fun z h v =>
        Or.elim v (s _ h) (dis _ (Or.inl h)),glue_assoc _ _ _ _ _ _ _⟩
    · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩ := j e
      have r : Apart P.v U.v := fun z h k => dis z h (Or.inl k)
      exact ⟨_,_,_,_,o,p.join u bc r,w,fun z h v =>
        Or.elim h (fun l => dis z l (Or.inr v)) (fun l => s z l v),
        (glue_assoc _ _ _ _ _ _ _).symm⟩
    · exact ⟨_,_,_,_,e,p,q,dis,rfl⟩

theorem openEdge (cy : Cycle G.adj C) (hit : C.e f) :
    ∃ T, Path G.adj f.1 f.2 T ∧ C = close T f.1 f.2 := by
  have orient : ∀ {u v T}, Same f u v → Path G.adj u v T → C = close T u v →
      ∃ R, Path G.adj f.1 f.2 R ∧ C = close R f.1 f.2 := by
    intro u v T o p eq
    rcases o with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]; exact ⟨_,p,eq⟩
    rw [l,r,eq]
    refine ⟨_,reversePath p,?_⟩
    unfold close; congr 1; funext e; exact propext (or_congr Iff.rfl flip)
  obtain ⟨a,b,P,p,ba,_,rfl⟩ := cy
  rcases (show P.e f ∨ Same f a b from hit) with h|h
  · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩ := splitEdge p h
    apply orient o ((reversePath u).join (reversePath w) (G.sym ba) s)
    unfold close glue
    congr 1
    funext e
    simp only [or_assoc,or_comm,or_left_comm]
  exact orient h p rfl

def Free (M : Matching n) (a b : V n) := ∀ e ∈ M, ¬ Same e a b
def WalkIn (M : Matching n) (P : Trace n) (a b : V n) :=
  ∀ S : Region n, S a → (∀ x y, S x → P.e (x,y) → Free M x y → S y) → S b

theorem WalkIn.symm (h : WalkIn M P a b) (p : Path G.adj x y P) : WalkIn M P b a := by
  intro S hb step
  apply Classical.byContradiction
  intro ha
  exact h (fun z => ¬ S z) ha (fun i j hi e fr hj =>
    hi (step j i hj (path_flip_edge p e) (fun f hf u => fr _ hf (flip.mp u)))) hb

theorem segWalk (h : OnSegment G M C x y) (eq : C = close P a b)
    (m : (a,b) ∈ M) : WalkIn M P x y := by
  obtain ⟨xx,yy,T,t⟩ := h; clear xx yy
  subst C
  intro S hx step
  induction t with
  | one => exact hx
  | @join u v w z A B l r e dis i j =>
    apply j
    apply step v w (i hx) _ e.1.2
    rcases (show P.e (v,w) ∨ Same (v,w) a b from e.2) with h|⟨h,k⟩|⟨h,k⟩
    · exact h
    · exact (e.1.2 _ m (Or.inl ⟨h.symm,k.symm⟩)).elim
    · exact (e.1.2 _ m (Or.inr ⟨k.symm,h.symm⟩)).elim

theorem barrier (p : Path G.adj a b P) (mf : f ∈ M) (hit : P.e f) :
    ¬ WalkIn M P a b := by
  obtain ⟨x,y,U,W,o,u,w,s,rfl⟩ := splitEdge p hit
  intro h
  apply s b _ w.ends.2
  apply h U.v u.ends.1
  intro i j hi e fr
  rcases (show U.e (i,j) ∨ W.e (i,j) ∨ Same (i,j) x y from e)
    with e|e|⟨l,r⟩|⟨l,r⟩
  · exact (u.inc e).2
  · exact (s _ hi (w.inc e).1).elim
  · exact (fr _ mf (by rw [show i=x from l,show j=y from r]; exact o)).elim
  · exact (fr _ mf (by rw [show i=y from l,show j=x from r]; exact flip.mp o)).elim

theorem tailWalk (p : Path G.adj c b Q) (na : ¬ Q.v a)
    (h : WalkIn M (glue (point a) Q a c) x y) (ny : y ≠ a) :
    WalkIn M Q (if x = a then c else x) y := by
  intro S hS step
  have start : (x = a ∧ S c) ∨ (x ≠ a ∧ S x) := by
    split at hS
    · exact Or.inl ⟨by assumption,hS⟩
    · exact Or.inr ⟨by assumption,hS⟩
  have hy := h (fun z => (z = a ∧ S c) ∨ (z ≠ a ∧ S z)) start (by
    intro i j hi e fr
    change (False ∨ Q.e (i,j) ∨ (i=a ∧ j=c) ∨ (i=c ∧ j=a)) at e
    have ca : c ≠ a := fun eq => na (eq ▸ p.ends.1)
    rcases e with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · have ni : i ≠ a := fun eq => na (eq ▸ (show Q.v i from (p.inc e).1))
      have nj : j ≠ a := fun eq => na (eq ▸ (show Q.v j from (p.inc e).2))
      exact Or.inr ⟨nj,step i j (hi.resolve_left (fun h => ni h.1)).2 e fr⟩
    · exact Or.inr ⟨ca,(hi.resolve_right (fun h => h.1 rfl)).2⟩
    · exact Or.inl ⟨rfl,(hi.resolve_left (fun h => ca h.1)).2⟩)
  exact (hy.resolve_left (fun h => ny h.1)).2

theorem shave {a b x : V n} {P : Trace n} (p : Path G.adj a b P) (h : WalkIn M P a x)
    (mf : f ∈ M) (hit : P.e f) :
    ∃ T, Path G.adj x b T ∧ (∀ v, T.v v → P.v v) ∧
      (∀ g, T.e g → P.e g) ∧
      (∀ g ∈ M, P.e g → T.e g) ∧
      (∀ y, WalkIn M P b y → WalkIn M T b y) ∧
      T.size ≤ P.size ∧ (x = a → T = P) ∧
      (x ≠ a → ¬ T.v a ∧ T.size < P.size ∧
        (P.size = T.size + 1 → P.e (a,x) ∧ G.adj a x ∧
        (∀ z, P.v z → z ≠ a → T.v z) ∧
        (∀ i j, P.e (i,j) → i ≠ a → j ≠ a → T.e (i,j)))) := by
  by_cases xa : x = a
  · subst x
    exact ⟨_,p,fun _ t => t,fun _ t => t,fun _ _ t => t,fun _ t => t,Nat.le_refl _,fun _ => rfl,fun e => (e rfl).elim⟩
  rcases peel p with ⟨_,eq⟩|⟨z,Q,q,az,na,rfl⟩
  · rw [eq] at hit; exact False.elim hit
  have fr : Free M a z := by
    apply Classical.byContradiction
    intro no
    apply xa
    apply h (fun v => v = a) rfl
    intro i j eq e t
    subst i
    change False ∨ Q.e (a,j) ∨ (a=a ∧ j=z) ∨ (a=z ∧ j=a) at e
    rcases e with e|e|⟨_,rfl⟩|⟨_,eq⟩
    · contradiction
    · exact (na (q.inc e).1).elim
    · exact (no t).elim
    · exact eq
  have keep : ∀ g ∈ M, (glue (point a) Q a z).e g → Q.e g := by
    intro g mg u
    exact (Or.resolve_left u (fun h => h)).resolve_right (fr g mg)
  have w := tailWalk q na h xa
  simp only [if_pos rfl] at w
  have dec : Q.size < (glue (point a) Q a z).size := by simp [glue,point,Nat.add_comm]
  obtain ⟨T,t,sub,es,k,r,l,same,d⟩ := shave q w mf (keep _ mf hit)
  refine ⟨T,t,fun v hv => Or.inr (sub v hv),fun g u => Or.inr (Or.inl (es g u)),fun g mg e => k _ mg (keep g mg e),?_,
    by simp only [glue,point]; omega,fun e => (xa e).elim,fun _ => ⟨fun e => na (sub _ e),
    by simp only [glue,point]; omega,?_⟩⟩
  · intro y hy
    have ya : y ≠ a := by
      intro eq; subst y; exact barrier p mf hit (hy.symm p)
    have ba : b ≠ a := fun eq => na (eq ▸ q.ends.2)
    apply r
    simpa only [if_neg ba] using tailWalk q na hy ya
  · intro eq
    simp only [glue,point] at eq
    have xz : x = z := Classical.byContradiction fun ne =>
      Nat.not_lt_of_ge (by omega) (d ne).2.1
    subst x
    have tq : T = Q := by
      -- In the equal-size case the tail lost no vertices.
      exact same rfl
    subst T
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),az,?_,?_⟩
    · intro i hi ne
      exact Or.resolve_left hi ne
    · intro i j h ni nj
      exact (Or.resolve_left h (fun z => z)).resolve_right (fun o =>
        o.elim (fun t => ni t.1) (fun t => nj t.2))
termination_by P.size
decreasing_by subst_vars; assumption

end LW
