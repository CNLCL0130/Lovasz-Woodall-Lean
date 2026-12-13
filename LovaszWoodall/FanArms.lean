import LovaszWoodall.FanMap
namespace LW.Fan
variable {n : Nat} {G : Graph n} {R : List (V n)} {x r s v : V n}
  {T : V n → V n} {X : Region n}

inductive Line (T : V n → V n) (x r : V n) : V n → Prop
  | start : Line T x r r
  | step {v} : Line T x r v → T v ≠ x → Line T x r (T v)

abbrev Routing (G : Graph n) (R : List (V n)) (x : V n) (T : V n → V n) :=
  Valid (Next G R) x (fun i => i ≠ x) T

theorem Line.off (l : Line T x r v) (mr : r ∈ R) (out : x ∉ R) : v ≠ x := by
  cases l with
  | start => exact fun eq => out (eq ▸ mr)
  | step _ h => exact h

theorem Line.unique (t : Routing G R x T) (out : x ∉ R) (mr : r ∈ R) (ms : s ∈ R)
    (l : Line T x r v) (k : Line T x s v) : r=s := by
  induction l with
  | start =>
    cases k with
    | start => rfl
    | step h _ => exact ((t.1 _ (h.off ms out)).1 mr).elim
  | @step i h ne ih =>
    generalize eq : T i = w at k
    cases k with
    | start => exact ((t.1 _ (h.off mr out)).1 (eq.symm ▸ ms)).elim
    | step d _ =>
      have a := t.2 _ _ (h.off mr out) (d.off ms out) eq ne
      exact ih (a.symm ▸ d)

theorem Line.terminal (t : Routing G R x T) (out : x ∉ R) (mr : r ∈ R)
    (l : Line T x r v) (m : v ∈ R) : v=r :=
  l.unique t out mr m .start |>.symm

theorem Line.reaches (t : Routing G R x T) (out : x ∉ R) (mr : r ∈ R) :
    ∃ v, Line T x r v ∧ T v=x := by
  classical
  let A := (List.finRange n).filter (fun i => decide (Line T x r i))
  have mem : ∀ i, i ∈ A ↔ Line T x r i := by intro i; simp [A,inRange i]
  have nd : A.Nodup := List.Pairwise.filter _ (fin_nd n)
  have m := (mem _).mpr .start
  apply Classical.byContradiction
  intro no
  have nt : (A.map T).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j mi mj ne eq
    have h := (mem _).mp mi
    exact ne (t.2 _ _ (h.off mr out) (((mem _).mp mj).off mr out) eq
      (fun z => no ⟨i,h,z⟩))
  obtain ⟨B,b,_,_⟩ := remove_all (A.map T) (A.erase r) nt (by
    intro i mi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mi
    have l := (mem _).mp hv
    have ne : T v ≠ r := fun e => (t.1 _ (l.off mr out)).1 (e.symm ▸ mr)
    exact (List.mem_erase_of_ne ne).mpr ((mem _).mpr (.step l (fun e => no ⟨v,l,e⟩))))
  have := List.length_pos_of_mem m
  rw [List.length_map,List.length_erase_of_mem m] at b
  omega

theorem Line.path (t : Routing G R x T) (out : x ∉ R) (mr : r ∈ R)
    (l : Line T x r v) :
    ∃ P, Path G.adj r v P ∧ ∀ i, P.v i → Line T x r i := by
  induction l with
  | start => exact ⟨_,.one _,fun i h => (show i=r from h).symm ▸ Line.start⟩
  | @step i h ne ih =>
    obtain ⟨P,p,sub⟩ := ih
    by_cases m : P.v (T i)
    · obtain ⟨_,_,q,_,a,_⟩ := fork p m
      exact ⟨_,q,fun _ b => sub _ (a _ b)⟩
    have e := (t.1 _ (h.off mr out)).2.resolve_left (fun eq => m (eq ▸ p.ends.2))
    refine ⟨_,p.join (.one _) e (fun v d eq => m ((show v=T i from eq) ▸ d)),?_⟩
    intro v d
    exact Or.elim d (sub _) (fun eq => (show v=T i from eq).symm ▸ Line.step h ne)

/-- A boundary is only required to contain all neighbors outside X. -/
def Boundary (G : Graph n) (X : Region n) (R : List (V n)) :=
  (∀ r ∈ R, ¬ X r) ∧ ∀ i, X i → ∀ j, G.adj i j → ¬ X j → j ∈ R

structure System (G : Graph n) (x : V n) (R : List (V n)) (X : Region n) where
  root : X x
  boundary : Boundary G X R
  color : V n → V n
  fix : ∀ r ∈ R, color r = r
  arm : ∀ r ∈ R, ∃ v P, Path G.adj r v P ∧ G.adj v x ∧
    (∀ i, P.v i → i ≠ x ∧ color i = r ∧ (i=r ∨ X i))

theorem make (h : KConnected G R.length) (hx : X x) (bd : Boundary G X R) :
    Nonempty (System G x R X) := by
  classical
  have out : x ∉ R := fun m => bd.1 _ m hx
  obtain ⟨T,t⟩ := fan_map h out
  let col := fun v => if m : ∃ r ∈ R, Line T x r v then Classical.choose m else v
  have eq : ∀ r ∈ R, ∀ v, Line T x r v → col v = r := by
    intro r mr v l
    have e : ∃ s ∈ R, Line T x s v := ⟨_,mr,l⟩
    simp only [col,dif_pos e]
    exact Line.unique t out (Classical.choose_spec e).1 mr (Classical.choose_spec e).2 l
  refine ⟨⟨hx,bd,col,fun r m => eq _ m _ .start,?_⟩⟩
  intro r mr
  obtain ⟨v,l,e⟩ := Line.reaches t out mr
  obtain ⟨P,p,sub⟩ := l.path t out mr
  have vx := l.off mr out
  have adj : G.adj v x := by
    have a := (t.1 v vx).2
    rw [e] at a; exact a.resolve_left vx
  have inside : ∀ i, P.v i → i=r ∨ X i := by
    have aux : ∀ {a b Q}, Path G.adj a b Q → (∀ j, Q.v j → Line T x r j) →
        ¬ Q.v r → X a → ∀ j, Q.v j → X j := by
      intro a b Q q
      induction q with
      | one => intro _ _ m i h; exact (show i=_ from h).symm ▸ m
      | join u w uw _ left right =>
        intro sub' off ha i hi
        have s := left (fun _ k => sub' _ (.inl k)) (fun k => off (.inl k)) ha
        have d := s _ u.ends.2
        have j := sub' _ (.inr w.ends.1)
        have k := Classical.byContradiction (fun no =>
          off (.inr ((j.terminal t out mr (bd.2 _ d _ uw no)) ▸ w.ends.1)))
        exact Or.elim hi (s _) (right (fun _ m => sub' _ (.inr m))
          (fun m => off (.inr m)) k _)
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,off,rfl⟩
    · exact fun _ h => .inl h
    have m : X v := Classical.byContradiction (fun no =>
      off ((l.terminal t out mr (bd.2 _ hx _ (G.sym adj) no)) ▸ q.ends.2))
    exact fun i hi => Or.imp_right (aux (reversePath q) (fun _ k => sub _ (.inr k)) off m i) hi
  exact ⟨_,_,p,adj,fun i m => ⟨(sub _ m).off mr out,eq _ mr _ (sub _ m),inside _ m⟩⟩
end LW.Fan
