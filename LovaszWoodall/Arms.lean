import LovaszWoodall.Exclusion
namespace LW
variable {n : Nat} {G : Graph n} {H : Hop.System n} {W U V : Region n}
  {x y t s : LW.V n} {P : Trace n} {e : Edge n}

/-- The portion of an attachment path strictly outside the central block. -/
inductive Arm (G : Graph n) (U : Region n) (x t : LW.V n) : Prop
| direct : G.adj x t → Arm G U x t
| via {a b L} : G.adj x a → Path G.adj a b L → G.adj b t →
    (∀ z, L.v z → U z) → Arm G U x t

theorem Arm.prepend (arm : Arm G U x t) (p : Path G.adj t s P)
    (sep : Apart U P.v) :
    ∃ a Q, G.adj x a ∧ Path G.adj a s Q ∧
      (∀ z, Q.v z → U z ∨ P.v z) ∧ (∀ f, P.e f → Q.e f) := by
  cases arm with
  | direct h => exact ⟨t,P,h,p,fun _ h => Or.inr h,fun _ h => h⟩
  | @via a b L h l bt sub =>
    have dis : Apart L.v P.v := fun z hz => sep z (sub _ hz)
    exact ⟨a,_,h,l.join p bt dis,fun z hz => Or.imp_left (sub z) hz,
      fun _ hf => Or.inr (Or.inl hf)⟩

theorem glue_block (l : Arm G U x t) (r : Arm G V y s)
    (p : Path G.adj t s P) (hit : P.e e)
    (uv : Apart U V) (up : Apart U P.v) (vp : Apart V P.v)
    (sub : ∀ z, U z ∨ V z ∨ P.v z → W z) :
    ∃ a b T, Path G.adj a b T ∧ (∀ z, T.v z → W z) ∧
      G.adj x a ∧ G.adj b y ∧ T.e e := by
  obtain ⟨a,Q,xa,q,qs,qe⟩ := l.prepend p up
  have vq : Apart V Q.v := by
    intro z hv hq
    exact (qs z hq).elim (fun hu => uv z hu hv) (vp z hv)
  obtain ⟨b,T,yb,w,ws,we⟩ := r.prepend (reversePath q) vq
  refine ⟨a,b,T,reversePath w,?_,xa,G.sym yb,we e (qe e hit)⟩
  intro z hz
  apply sub
  rcases ws z hz with h|h
  · exact Or.inr (Or.inl h)
  exact Or.imp_right Or.inr (qs z h)

/-- Block given as a finite graph with an embedding into the ambient graph. -/
structure BlockMap (G : Graph n) (W : Region n) (m : Nat) where
  B : Graph m
  map : LW.V m → LW.V n
  inj : ∀ i j, map i = map j → i = j
  inside : ∀ i, W (map i)
  edge : ∀ i j, B.adj i j → G.adj (map i) (map j)

variable {m : Nat}
theorem BlockMap.lift (L : BlockMap G W m) {i j : LW.V m} {T : Trace m}
    (p : Path L.B.adj i j T) :
    ∃ Q, Path G.adj (L.map i) (L.map j) Q ∧
      (∀ z, Q.v z → ∃ k, T.v k ∧ L.map k = z) ∧
      ∀ a b, T.e (a,b) → Q.e (L.map a,L.map b) := by
  induction p with
  | one i =>
    refine ⟨_,.one _,fun z h => ⟨i,rfl,Eq.symm h⟩,?_⟩
    exact fun _ _ h => False.elim h
  | @join i j k l P Q p q e dis ih jh =>
    obtain ⟨A,r,rv,re⟩ := ih
    obtain ⟨B,s,sv,se⟩ := jh
    have sep : Apart A.v B.v := by
      intro z u v
      obtain ⟨c,hc,ec⟩ := rv z u
      obtain ⟨d,hd,ed⟩ := sv z v
      have := L.inj c d (ec.trans ed.symm)
      subst d
      exact dis c hc hd
    refine ⟨_,r.join s (L.edge j k e) sep,?_,?_⟩
    · intro z hz
      rcases (show A.v z ∨ B.v z from hz) with h|h
      · obtain ⟨c,hc,ec⟩ := rv z h
        exact ⟨c,Or.inl hc,ec⟩
      obtain ⟨c,hc,ec⟩ := sv z h
      exact ⟨c,Or.inr hc,ec⟩
    · intro a b h
      change P.e (a,b) ∨ Q.e (a,b) ∨ (a=j ∧ b=k) ∨ (a=k ∧ b=j) at h
      rcases h with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (re _ _ h)
      · exact Or.inr (Or.inl (se _ _ h))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem buildThroughBlock (L : BlockMap G W m) (i j a b : LW.V m)
    (ne : i ≠ j) (ab : L.B.adj a b)
    (block : KConnected L.B 2 ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a))
    (uv : Apart U V)
    (sub : ∀ z, U z ∨ V z → W z)
    (off : ∀ k, ¬ U (L.map k) ∧ ¬ V (L.map k))
    (left : ∀ z, H.seed true z → Arm G U z (L.map i))
    (right : ∀ z, H.seed false z → Arm G V z (L.map j)) :
    ThroughBlock G H W (L.map a,L.map b) := by
  have route : ∃ T, Path L.B.adj i j T ∧ T.e (a,b) := by
    rcases block with h|h
    · exact path_through_edge h ne ab
    have sep : Apart (point i).v (point j).v := fun _ hi hj => ne (Eq.trans (Eq.symm hi) hj)
    have edge : L.B.adj i j := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ab
      exact L.B.sym ab
    refine ⟨_,(Path.one i).join (.one j) edge sep,Or.inr (Or.inr ?_)⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  obtain ⟨T,t,ht⟩ := route
  obtain ⟨Q,q,qs,qe⟩ := L.lift t
  intro x y hx hy _
  apply glue_block (left x hx) (right y hy) q (qe a b ht) uv
  · intro z hu hz
    obtain ⟨k,_,rfl⟩ := qs _ hz
    exact (off k).1 hu
  · intro z hv hz
    obtain ⟨k,_,rfl⟩ := qs _ hz
    exact (off k).2 hv
  · intro z h
    rcases h with u|v|r
    · exact sub z (Or.inl u)
    · exact sub z (Or.inr v)
    obtain ⟨k,_,rfl⟩ := qs _ r
    exact L.inside k

#print axioms buildThroughBlock
end LW
