import LovaszWoodall.Balance
import LovaszWoodall.Select
namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {P : Trace n}
  {f g : Edge n} {u v : Choice G M} {a b x y : V n}

/-- The two colors have the same number of actual segment endpoints.
    In a matching cycle each segment contributes exactly two endpoints. -/
noncomputable def endpointCount (u : Choice G M) (R : Region n) (i : Edge n) :=
  if i = u.edge then 0 else ink R i.1 + ink R i.2

def EqualEnds (u : Choice G M) :=
  (M.map (endpointCount u u.pr.col.red)).sum =
    (M.map (endpointCount u u.pr.col.blue)).sum

theorem mass_balanced (eq : EqualEnds u) : BalancedEnds u := by
  have col : ∀ z, u.cyc.v z → ink u.pr.col.red z + ink u.pr.col.blue z = 1 := by
    intro z hz
    rcases (u.pr.col.part z).mp hz with l|l
    · have no : ¬u.pr.col.blue z := u.pr.col.apart z l
      simp [ink,l,no]
    · have no : ¬u.pr.col.red z := fun t => u.pr.col.apart z t l
      simp [ink,l,no]
  have all : ∀ L : Matching n, (∀ i ∈ L, i ∈ M) →
      2*(L.map (mass u)).sum + (L.map (endpointCount u u.pr.col.blue)).sum =
      2*L.length + (L.map (endpointCount u u.pr.col.red)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      intro sub
      have t := ih (fun z hz => sub _ (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      by_cases m : e = u.edge
      · simp only [mass,endpointCount,m,if_true]; omega
      have v := u.best.1.inc (u.rest _ (sub e (by simp)) m)
      have := col _ v.1
      have := col _ v.2
      simp only [mass,endpointCount,if_neg m]; omega
  have := all M (fun _ h => h)
  unfold EqualEnds at eq
  unfold BalancedEnds
  omega

def EndpointBalance : Prop :=
  ∀ {n} {G : Graph n} {M : Matching n}, Hyp G M → 3 ≤ M.length →
    Maximal G M → ∀ u : Choice G M, Shortest u → EqualEnds u

theorem arrange_selected (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (count : EndpointBalance) (opt : Optimal u)
    (mf : MixedAt u f) (mg : MixedAt u g) (ne : g ≠ f)
    (choice : u.mixed = 2 ∨ Across u.cyc f g f.2 g.1)
    (r : Cut u f) (hr : ExactCut r) : Arrangement r g := by
  by_cases p : Parallel r g
  · exact Or.inl p
  have d := choice.resolve_right (fun c => p (connected_parallel h opt.1 hr mg ne c))
  right
  refine ⟨d,?_⟩
  intro v eq ve sv
  exact two_preserve h opt (mass_balanced (count h k mx u opt.1))
    (mass_balanced (count h k mx v sv)) d mf mg ne hr eq ve sv p

theorem finish_normal (h : Hyp G M) (k : 3 ≤ M.length) (mx : Maximal G M)
    (bp : BridgeProfile) (count : EndpointBalance) (opt : Optimal u) (norm : Normal u)
    (link : MarkedLink G M u) : Goal G M := by
  obtain ⟨a,x,P,b,y,p,ra,bx,inter,nb,ab,l,ny,xy,r⟩ := link
  have rb := u.pr.redNeighbors b ab.2.1 l
  have by' := u.pr.blueNeighbors y xy.2.1 r
  obtain ⟨off,nx⟩ := clean_link h k mx bp opt.1 p ra bx inter
  have ne : x ≠ a := fun e => u.pr.col.apart _ ra (e ▸ bx)
  have clean : Clean u a x P := ⟨reversePath (p.mono (S := G.adj) (fun _ _ e => e.1)),ne,
    off.1,off.2,nx,fun _ l c => (inter _ l c).symm⟩
  rcases cut_twice k ra rb bx ab nb xy ny with aa|aa
  · obtain ⟨A⟩ := aa
    obtain ⟨S⟩ := split_close h clean A l r
    obtain ⟨f,g,mf,mg,lf,rg,dir⟩ := choose_pair h norm S.arcs ra rb bx by' ab xy
    have ng : g ≠ f := by
      intro eq; subst g
      exact S.arcs.dis _ (S.arcs.l.inc lf).1 (S.arcs.r.inc rg).1
    exact splice_selected h k mx bp opt S ra rb bx by' nx mf mg lf rg
      (arrange_selected h k mx count opt mf mg ng (dir.imp_right And.left))
      (arrange_selected h k mx count opt mg mf ng.symm (dir.imp_right And.right))
  obtain ⟨A⟩ := aa
  exact direct_close h clean A l r

/-- No path layout, cut, ordering or splice hypothesis. -/
theorem exchange_from_balance (bp : BridgeProfile) (count : EndpointBalance) : Exchange := by
  intro n G M h k mx u opt _ _
  obtain ⟨N,rep,hN,mN,l,v,best,norm⟩ := normalized h mx opt.1
  have kn : 3 ≤ N.length := by omega
  obtain ⟨j,_,eq⟩ := v.pr.balance
  have one := v.single
  have conn := hN.parity.resolve_left (by omega)
  exact Or.inl (transfer rep (finish_normal hN kn mN bp count best norm
    (mark_link v (link_exists v.pr.col conn))))

theorem main_partial (red : RemainingReduction) (s : Structure45)
    (comp : ShortComparison46) (ends : EndpointBalance) : Thm13 := by
  have bp : BridgeProfile := bridge_v4 s comp
  intro n₀ G₀ M₀ h₀
  refine theorem13_of_steps ?_ bp (exchange_from_balance bp ends) h₀
  intro n G M C h k mx b
  exact red h k mx b (ready b)

theorem result_partial (kawa : Kawarabayashi) (red : RemainingReduction)
    (s : Structure45) (comp : ShortComparison46) (ends : EndpointBalance) : LovaszWoodall :=
  conjecture_of_theorem13 two_case_closed kawa (main_partial red s comp ends)
#check result_partial
#print axioms result_partial
end LW
