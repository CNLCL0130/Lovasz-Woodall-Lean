import LovaszWoodall.Gain
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q U W : Trace n}
  {a b x y z : V n} {f g : Edge n} {H K : Region n}

theorem trim_free (p : Path G.adj a b P) (h : WalkIn M P a x) :
    ∃ T, Path G.adj x b T ∧ (∀ v, T.v v → P.v v) ∧ (∀ i ∈ M, P.e i → T.e i) := by
  by_cases hit : ∃ i ∈ M, P.e i
  · obtain ⟨i,m,e⟩ := hit
    obtain ⟨T,t,l,_,k,_⟩ := shave p h m e
    exact ⟨_,t,l,k⟩
  have vx : P.v x := h P.v p.ends.1 (fun _ _ _ e _ => (p.inc e).2)
  obtain ⟨_,_,_,r,_,sub,_⟩ := fork p vx
  exact ⟨_,reversePath r,sub,fun i m e => (hit ⟨i,m,e⟩).elim⟩

def AlongFree (M : Matching n) (P : Trace n) : Rel n :=
  fun i j => P.e (i,j) ∧ Free M i j

theorem tail_free (l : Path G.adj a x U) (r : Path G.adj z b W)
    (d : Apart U.v W.v) (q : Path (AlongFree M (glue U W x z)) z y Q)
    (avoid : ¬ Q.v x) : WalkIn M W z y := by
  have aux : ∀ {i j T}, Path (AlongFree M (glue U W x z)) i j T →
      ¬ T.v x → W.v i → W.v j ∧ WalkIn M W i j := by
    intro i j T t
    induction t with
    | one => exact fun _ h => ⟨h,fun _ a _ => a⟩
    | @join i j k m A B p s e _ left right =>
      intro no hi
      obtain ⟨wj,w⟩ := left (fun h => no (.inl h)) hi
      have edge : W.e (j,k) := by
        have E : U.e (j,k) ∨ W.e (j,k) ∨ (j=x ∧ k=z) ∨ (j=z ∧ k=x) := e.1
        rcases E with h|h|h|h
        · exact (d j (l.inc h).1 wj).elim
        · exact h
        · exact (no (.inl (h.1 ▸ p.ends.2))).elim
        exact (no (.inr (h.2 ▸ s.ends.1))).elim
      obtain ⟨v,h⟩ := right (fun u => no (.inr u)) (r.inc edge).2
      exact ⟨v,fun S start step => h S (step _ _ (w S start step) edge e.2) step⟩
  exact (aux q avoid r.ends.1).2

/-- Remove the open interval between two different marks on the common path. -/
theorem split_marks (p : Path G.adj a b P) (q : Path (AlongFree M P) x y Q)
    (ne : x ≠ y) :
    ∃ i j L R, ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧ Path G.adj i x L ∧
      Path G.adj y j R ∧ Apart L.v R.v ∧ (∀ v, L.v v ∨ R.v v → P.v v) ∧
      ∀ e ∈ M, P.e e → L.e e ∨ R.e e := by
  rcases peel_rel q with ⟨eq,_⟩|⟨z,V',t,h,no,_⟩
  · exact (ne eq).elim
  obtain ⟨i,j,U,W,ord,l,r,d,eq⟩ := split_at_oriented p (x:=x) (y:=z) h.1
  subst P
  obtain ⟨R,s,sub,k⟩ := trim_free r (tail_free l r d t no)
  refine ⟨_,_,_,_,ord,l,s,fun v m a => d v m (sub _ a),
    fun v m => m.imp_right (sub _),?_⟩
  intro e me pe
  rcases (show U.e e ∨ W.e e ∨ Same e x z from pe) with a|a|a
  · exact .inl a
  · exact .inr (k _ me a)
  exact (h.2 _ me a).elim

def Access46 (G : Graph n) (H : Region n) (f : Edge n) (x j : V n) :=
  ∃ c d T, Path G.adj c d T ∧ (∀ i, T.v i → H i) ∧ T.e f ∧ G.adj x c ∧ G.adj d j

theorem retained_ring (p : Path G.adj a b P) (ph : Apart P.v H) (pk : Apart P.v K)
    (hk : Apart H K) (cover : ∀ e ∈ M, P.e e ∨ e=f ∨ e=g)
    (q : Path (AlongFree M P) x y Q) (ne : x ≠ y)
    (left : ∀ j, j=a ∨ j=b → Access46 G H f x j)
    (right : ∀ i, i=a ∨ i=b → Access46 G K g y i) : Nonempty (Ring G M) := by
  obtain ⟨i,j,L,R,ord,l,r,lr,sub,keep⟩ := split_marks p q ne
  obtain ⟨c,d,T,t,ht,tf,xc,dj⟩ := left j (ord.elim (fun o => .inr o.2) (fun o => .inl o.2))
  obtain ⟨u,v,S,s,ks,sg,yu,vi⟩ := right i (ord.elim (fun o => .inl o.1) (fun o => .inr o.1))
  refine ⟨⟨i,x,c,d,j,y,u,v,L,T,R,S,l,t,reversePath r,s,
    fun w m h => ph w (sub _ (.inl m)) (ht _ h),lr,
    fun w m h => pk w (sub _ (.inl m)) (ks _ h),
    fun w h m => ph w (sub _ (.inr m)) (ht _ h),
    fun w h m => hk w (ht _ h) (ks _ m),
    fun w m h => pk w (sub _ (.inr m)) (ks _ h),xc,dj,yu,vi,?_⟩⟩
  intro e me
  rcases cover _ me with m|rfl|rfl
  · exact (keep _ me m).imp_right (fun h => .inr (.inl h))
  · exact .inr (.inl tf)
  exact .inr (.inr (.inr (.inl sg)))

structure ComparisonData (G : Graph n) (M : Matching n) (q : Nat) where
  a : V n
  b : V n
  P : Trace n
  H : Region n
  K : Region n
  f : Edge n
  g : Edge n
  p : Path G.adj a b P
  ph : Apart P.v H
  pk : Apart P.v K
  hk : Apart H K
  cover : ∀ e ∈ M, P.e e ∨ e=f ∨ e=g
  L : List (Marks n)
  size : L.length = q-2
  dl : Distribution L Marks.left
  dr : Distribution L Marks.right
  left : ∀ r ∈ L, ∀ x ∈ r.left, ∀ j, j=a ∨ j=b → Access46 G H f x j
  right : ∀ r ∈ L, ∀ y ∈ r.right, ∀ i, i=a ∨ i=b → Access46 G K g y i
  along : ∀ r ∈ L, ∀ x ∈ r.left, ∀ y ∈ r.right, x ≠ y → ∃ Q, Path (AlongFree M P) x y Q

theorem comparison_witness {q : Nat} (D : ComparisonData G M q) : MarkWitness G M q := by
  refine ⟨D.L,D.size,?_,D.dl,D.dr⟩
  intro r m x l y t ne
  obtain ⟨_,p⟩ := D.along r m x l y t ne
  exact retained_ring D.p D.ph D.pk D.hk D.cover p ne (D.left r m x l) (D.right r m y t)
end LW
