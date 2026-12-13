import LovaszWoodall.HopSingle
namespace LW.Block
open Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n}
  {a b x y z i j : V n} {D E : Region n} {f : Edge n}

noncomputable def enum (D : Region n) := (List.finRange n).filter (fun i => decide (D i))
@[simp] theorem mem : x ∈ enum D ↔ D x := by simp [enum,inRange x]
theorem nd (D : Region n) : (enum D).Nodup := List.Pairwise.filter _ (Fan.fin_nd n)
theorem length_le {L R : List (V n)} (d : L.Nodup) (s : ∀ i ∈ L, i ∈ R) : L.length ≤ R.length := by
  obtain ⟨_,h,_⟩ := Fan.remove_all _ _ d s; omega

def Join (G : Graph n) (D : Region n) (f : Edge n) (x y : V n) :=
  ∃ P, Path G.adj x y P ∧ (∀ i, P.v i → D i) ∧ P.e f

theorem Join.symm (h : Join G D f x y) : Join G D f y x := by
  obtain ⟨_,p,d,e⟩ := h; exact ⟨_,reversePath p,d,e⟩

structure Core (G : Graph n) (C : Trace n) (f : Edge n) (D : Region n) : Prop where
  off : Apart D C.v
  left : D f.1
  right : D f.2
  join : ∀ x y, D x → D y → x ≠ y → Join G D f x y

def MaxCore (G : Graph n) (C : Trace n) (f : Edge n) (D : Region n) :=
  Core G C f D ∧ ∀ E, Core G C f E → (∀ i, D i → E i) → ∀ i, E i → D i

theorem maximal (adj : G.adj f.1 f.2) (l : ¬ C.v f.1) (r : ¬ C.v f.2) :
    ∃ D, MaxCore G C f D := by
  have ex : Core G C f (EndOf f) := by
    refine ⟨fun _ m h => m.elim (fun e => l (e ▸ h)) (fun e => r (e ▸ h)),.inl rfl,.inr rfl,?_⟩
    intro x y a b ne
    have dis : Apart (point x).v (point y).v :=
      fun i e h => ne ((show i=x from e).symm.trans (show i=y from h))
    have o : Same f x y := by
      rcases a with i|i <;> rcases b with j|j
      · exact (ne (i.trans j.symm)).elim
      · exact .inl ⟨i.symm,j.symm⟩
      · exact .inr ⟨j.symm,i.symm⟩
      exact (ne (i.trans j.symm)).elim
    have xy : G.adj x y := by
      rcases o with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at adj
      · exact adj
      exact G.sym adj
    exact ⟨_,(Path.one _).join (.one _) xy dis,fun i h => Or.elim h
      (fun e => (show i=x from e).symm ▸ a) (fun e => (show i=y from e).symm ▸ b),.inr (.inr o)⟩
  obtain ⟨D,d,top⟩ := attain (Core G C f) (fun D => (enum D).length) n
    (fun D _ => by simpa using List.length_filter_le (fun i => decide (D i)) (List.finRange n))
    ⟨_,ex⟩
  refine ⟨_,d,?_⟩
  intro E e inc i hi
  apply Classical.byContradiction
  intro no
  have s : ∀ j ∈ i::enum D, j ∈ enum E := by
    intro j m
    rw [mem]
    rcases List.mem_cons.mp m with rfl|m
    · exact hi
    exact inc _ (mem.mp m)
  have le := length_le (List.nodup_cons.mpr ⟨fun h => no (mem.mp h),nd D⟩) s
  have := top E e
  simp only [List.length_cons] at le
  omega

theorem spread (p : Path G.adj a b P) (mx : P.v x) (my' : P.v y) (ne : x ≠ y) :
    ∃ i j U W, ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧ Path G.adj x i U ∧ Path G.adj y j W ∧
      Apart U.v W.v ∧ (∀ z, U.v z ∨ W.v z → P.v z) := by
  have go : ∀ {a b P}, Path G.adj a b P → P.v x → P.v y → x ≠ b →
      ∃ i j U W, ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧ Path G.adj x i U ∧ Path G.adj y j W ∧
      Apart U.v W.v ∧ (∀ z, U.v z ∨ W.v z → P.v z) := by
    intro a b P p hx hy xb
    obtain ⟨c,U,W,u,w,e,d,rfl⟩ := Fan.split_vertex p hx xb
    rcases (show U.v y ∨ W.v y from hy) with m|m
    · obtain ⟨z,L,T,l,t,j,s,rfl⟩ := Fan.split_vertex u m ne.symm
      have dis : Apart T.v W.v := fun i h => d _ (.inr h)
      refine ⟨_,_,_,_,.inr ⟨rfl,rfl⟩,(Path.one x).join w e
        (fun i eq h => dis _ ((show i=x from eq).symm ▸ t.ends.2) h),reversePath l,?_,?_⟩
      · intro i h k
        exact Or.elim h (fun eq => s i k ((show i=x from eq).symm ▸ t.ends.2))
          (d i (.inl k))
      intro i h
      exact h.elim (fun m => Or.imp_left (fun eq => Or.inr
        ((show i=x from eq).symm ▸ t.ends.2)) m) (fun k => .inl (.inl k))
    obtain ⟨_,_,_,t,_,sub,_⟩ := fork w m
    exact ⟨_,_,_,_,.inl ⟨rfl,rfl⟩,reversePath u,reversePath t,
      fun i h k => d _ h (sub _ k),fun i h => h.imp_right (sub _)⟩
  by_cases xb : x=b
  · have xa : x ≠ a := by
      intro xa
      subst b; subst a
      rcases peel p with ⟨_,rfl⟩|⟨_,_,t,_,off,_⟩
      · exact ne (show y=x from my').symm
      exact off t.ends.2
    obtain ⟨i,j,U,W,o,u,w,d,s⟩ := go (reversePath p) mx my' xa
    exact ⟨_,_,_,_,o.symm,u,w,d,s⟩
  exact go p mx my' xb

theorem ear (h : MaxCore G C f D) (da : D a) (db : D b) (ne : a ≠ b)
    (ax : G.adj a x) (yb : G.adj y b) (p : Path G.adj x y P)
    (off : Apart P.v D) (avoid : Apart P.v C.v) : False := by
  let E : Region n := fun i => D i ∨ P.v i
  have one : ∀ i j, P.v i → D j → Join G E f i j := by
    intro i j mi dj
    obtain ⟨U,W,u,w,l,r,_⟩ := fork p mi
    have go : ∀ {t z Q}, D t → t ≠ j → Path G.adj z i Q → G.adj z t →
        (∀ v, Q.v v → P.v v) → Join G E f i j := by
      intro t z Q dt tj q e sub
      obtain ⟨T,t,s,k⟩ := h.1.join _ _ dt dj tj
      exact ⟨_,(reversePath q).join t e (fun v m g => off _ (sub _ m) (s _ g)),
        fun v m => Or.elim m (fun a => .inr (sub _ a)) (fun a => .inl (s _ a)),.inr (.inl k)⟩
    by_cases eq : a=j
    · exact go db (fun m => ne (eq.trans m.symm)) w yb r
    exact go da eq u (G.sym ax) l
  have ext : Core G C f E := by
    refine ⟨fun i m => Or.elim m (h.1.off i) (avoid i),.inl h.1.left,.inl h.1.right,?_⟩
    intro i j m l ij
    rcases m with m|m <;> rcases l with l|l
    · obtain ⟨_,q,s,k⟩ := h.1.join i j m l ij
      exact ⟨_,q,fun _ e => .inl (s _ e),k⟩
    · exact (one j i l m).symm
    · exact one i j m l
    obtain ⟨c,d,U,W,o,u,w,sep,sub⟩ := spread p m l ij
    obtain ⟨r,s,dr,ds,rs,cr,sd⟩ : ∃ r s, D r ∧ D s ∧ r ≠ s ∧ G.adj c r ∧ G.adj s d := by
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,_,da,db,ne,G.sym ax,G.sym yb⟩
      exact ⟨_,_,db,da,ne.symm,yb,ax⟩
    obtain ⟨T,q,su,k⟩ := h.1.join _ _ dr ds rs
    have a₁ : Apart U.v T.v := fun z g e => off _ (sub _ (.inl g)) (su _ e)
    have a₂ : Apart (glue U T c r).v W.v := fun z g e =>
      Or.elim g (fun v => sep _ v e) (fun v => off _ (sub _ (.inr e)) (su _ v))
    refine ⟨_,(u.join q cr a₁).join (reversePath w) sd a₂,?_,.inl (.inr (.inl k))⟩
    intro z g
    exact Or.elim g (fun m => Or.elim m (fun v => .inr (sub _ (.inl v)))
      (fun v => .inl (su _ v))) (fun v => .inr (sub _ (.inr v)))
  exact off _ p.ends.1 (h.2 E ext (fun _ m => .inl m) _ (.inr p.ends.1))
end LW.Block
