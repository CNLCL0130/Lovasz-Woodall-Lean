import LovaszWoodall.HopV4
namespace LW
variable {n : Nat} {G : Graph n} {H : Hop.System n} {I : Hop.Inv n}
  {x y a b : V n} {P Q : Trace n} {M R : Matching n} {W : Region n}

/-- Two distinct initial endpoints can be joined through H.
    P is the nonempty interior of that path, containing the omitted edge. -/
def ThroughBlock (G : Graph n) (H : Hop.System n) (W : Region n) (e : Edge n) :=
  ∀ x y, H.seed true x → H.seed false y → x ≠ y →
    ∃ a b P, Path G.adj a b P ∧ (∀ z, P.v z → W z) ∧
      G.adj x a ∧ G.adj b y ∧ P.e e

theorem exclude45 {e : Edge n}
    (no : ¬ Goal G M) (cover : ∀ f ∈ M, f = e ∨ f ∈ R)
    (blockPath : ThroughBlock G H W e)
    (sx : H.seed true x) (sy : H.seed false y) (ne : x ≠ y)
    (q : Path G.adj x y Q) (out : Apart Q.v W) (allR : Through R Q) : False := by
  obtain ⟨a,b,P,p,inside,xa,by',hit⟩ := blockPath x y sx sy ne
  have sep : Apart Q.v P.v := fun z h k => out z h (inside z k)
  have cy := q.join (reversePath p) (G.sym by') sep
  apply no
  refine ⟨_,⟨_,_,_,cy,G.sym xa,?_,rfl⟩,?_⟩
  · have := q.size_two ne
    have := p.size_pos
    simp only [glue]
    omega
  · intro f hf
    rcases cover f hf with h|h
    · subst f; exact Or.inl (Or.inr (Or.inl hit))
    exact Or.inl (Or.inl (allR _ h))

/-- Derive (1) and (3) in the single omitted edge application, assuming
    complementary arcs and the block paths. There are no extra pairs. -/
theorem hop45 {e : Edge n}
    (no : ¬ Goal G M) (cover : ∀ f ∈ M, f = e ∨ f ∈ R)
    (blockPath : ThroughBlock G H W e)
    (empty : ∀ z, ¬ H.pair (H.piece z))
    (arc : ∀ u v, Hop.Direct H u v →
      ∃ T, Path G.adj u v T ∧ Apart T.v W ∧ Through R T)
    (start : Hop.Start G H I) (cut : Hop.CutV4 G H I) (rev : Hop.SymInv I)
    (keep : ∀ u v T, I true 0 0 u v T → Apart T.v W ∧ Through R T)
    (hx : Hop.Reached H true x) (hy : Hop.Reached H false y) : ¬ Hop.Direct H x y := by
  have seeds : Hop.SeedsOK H := by
    refine ⟨fun z _ => empty z,?_⟩
    intro u v hu hv _ d
    obtain ⟨T,p,s,t⟩ := arc u v d
    exact exclude45 no cover blockPath hu hv d.2 p s t
  have exclude : Hop.NoPath G H W R [] := by
    intro u v T hu hv fr p pay
    have ne : u ≠ v := by
      intro h
      subst v
      exact fr.elim (fun l => l hv) (fun l => l hu)
    exact exclude45 no cover blockPath hu hv ne p pay.1 pay.2.1
  have inv : ∀ u v T, I true 0 0 u v T →
      H.pair (H.piece u) ∨ Hop.Payload W R [] T := by
    intro u v T hi
    exact Or.inr ⟨(keep u v T hi).1,(keep u v T hi).2,by simp⟩
  exact fun d => Hop.hopping_v4_of_geometry seeds start cut rev inv exclude hx hy (Or.inl d)

/-- The forbidden common component test of 3.5, for either endpoint order. -/
theorem distinct_footprints {A B : Region n} (_hx : H.seed true x)
    (_hy : H.seed false y) (fr : Hop.Fresh H true x y)
    (ax : A x) (by' : B y) (left : ∀ z, A z → H.seed true z)
    (right : ∀ z, B z → H.seed false z) : A ≠ B := by
  intro eq
  subst B
  exact fr.elim (fun h => h (right _ ax)) (fun h => h (left _ by'))

#print axioms hop45
end LW
