import LovaszWoodall.Alternating
namespace LW.Multi
open Block HopOne Classical
variable {n : Nat} {a b c d u v x y z i : V n} {P Q L R : Trace n}
  {G : Graph n} {M : Matching n} {A B U : Region n}

theorem restrict_good (good : Good M P) (sub : ∀ i, Q.v i → P.v i)
    (keep : ∀ e ∈ M, P.e e → Q.v e.1 ∨ Q.v e.2 → Q.e e) : Good M Q := by
  intro e m
  rcases good _ m with h|h
  · by_cases k : Q.v e.1 ∨ Q.v e.2
    · exact .inl (keep _ m h k)
    exact .inr ⟨fun z => k (.inl z),fun z => k (.inr z)⟩
  exact .inr ⟨fun v => h.1 (sub _ v),fun v => h.2 (sub _ v)⟩

theorem halves (p : Path G.adj a b P) (q : Path G.adj c d Q)
    (dis : Apart P.v Q.v) (h : Good M (glue P Q b c)) (off : ¬ SupportedBy M b) :
    Good M P ∧ Good M Q := by
  have free : ∀ e ∈ M, (glue P Q b c).e e → P.e e ∨ Q.e e := by
    intro e m v
    rcases (show P.e e ∨ Q.e e ∨ Same e b c from v) with l|l|⟨l,_⟩|⟨_,l⟩
    · exact .inl l
    · exact .inr l
    · exact (off ⟨_,m,.inl l.symm⟩).elim
    exact (off ⟨_,m,.inr l.symm⟩).elim
  constructor
  · apply restrict_good h (fun _ m => .inl m)
    intro e m t k
    exact (free e m t).resolve_right fun z =>
      k.elim (fun u => dis _ u (q.inc z).1) (fun u => dis _ u (q.inc z).2)
  apply restrict_good h (fun _ m => .inr m)
  intro e m t k
  exact (free e m t).resolve_left fun z =>
    k.elim (dis _ (p.inc z).1) (dis _ (p.inc z).2)

theorem last_contact {a x : V n} {P : Trace n} (p : Path G.adj a b P) (good : Good M P)
    (off : ∀ i, P.v i → A i → ¬ SupportedBy M i)
    (h : P.v x) (m : A x) (nb : ¬ A b) :
    ∃ i j Q, P.v i ∧ A i ∧ G.adj i j ∧ Path G.adj j b Q ∧
      Good M Q ∧ Apart A Q.v ∧ ∀ v, Q.v v → P.v v := by
  obtain ⟨j,U,W,l,r,e,d,rfl⟩ := Fan.split_vertex p h (show x ≠ b from fun t => nb (t ▸ m))
  have w := (halves l r d good (off _ (.inl l.ends.2) m)).2
  by_cases t : Apart A W.v
  · exact ⟨_,_,_,.inl l.ends.2,m,e,r,w,t,fun _ m => .inr m⟩
  have ex : ∃ i, W.v i ∧ A i := Classical.byContradiction
    (fun z => t (fun _ a b => z ⟨_,b,a⟩))
  obtain ⟨i,k,s⟩ := ex
  obtain ⟨z,b,Q,v,a,e,q,h,d,sub⟩ := last_contact r w (fun _ v => off _ (.inr v)) k s nb
  exact ⟨_,_,_,.inr v,a,e,q,h,d,fun _ m => .inr (sub _ m)⟩
termination_by P.size
decreasing_by subst_vars; simp only [glue]; have := l.size_pos; omega

theorem first_contact (p : Path G.adj a b P) (good : Good M P)
    (h : P.v x) (off : ¬ SupportedBy M x) :
    ∃ T, Path G.adj a x T ∧ Good M T ∧ ∀ i, T.v i → P.v i := by
  by_cases e : x=b
  · subst x; exact ⟨_,p,good,fun _ m => m⟩
  obtain ⟨_,_,_,l,r,_,d,rfl⟩ := Fan.split_vertex p h e
  exact ⟨_,l,(halves l r d good off).1,fun _ m => .inl m⟩

theorem glue_good (p : Good M P) (q : Good M Q) (x y : V n) :
    Good M (glue P Q x y) := by
  intro e m
  rcases p _ m with l|l
  · exact .inl (.inl l)
  rcases q _ m with r|r
  · exact .inl (.inr (.inl r))
  exact .inr ⟨fun v => Or.elim v l.1 r.1,fun v => Or.elim v l.2 r.2⟩

theorem meet_good (p : Path G.adj a b P) (q : Path G.adj c d Q)
    (gp : Good M P) (gq : Good M Q) (e : G.adj b c)
    (s : ∀ i, P.v i → Q.v i → ¬ SupportedBy M i) (nd : ¬ P.v d) :
    ∃ T, Path G.adj a d T ∧ Good M T ∧ ∀ i, T.v i → P.v i ∨ Q.v i := by
  by_cases sep : Apart P.v Q.v
  · exact ⟨_,p.join q e sep,glue_good gp gq _ _,fun _ m => m⟩
  obtain ⟨i,k,w⟩ : ∃ i, Q.v i ∧ P.v i :=
    Classical.byContradiction (fun no => sep (fun _ v h => no ⟨_,h,v⟩))
  obtain ⟨u,v,W,l,r,t,h,g,z,sub⟩ := last_contact q gq (fun _ m a => s _ a m) k w nd
  obtain ⟨_,j,y,c⟩ := first_contact p gp r (s _ r l)
  exact ⟨_,j.join h t (fun _ m => z _ (c _ m)),glue_good y g _ _,
    fun _ m => Or.imp (c _) (sub _) m⟩

theorem extend_good (p : Path G.adj a b P) (good : Good M P) (nb : ¬ U b)
    (avoid : ∀ i, U i → ¬ SupportedBy M i) (arm : Arm G U x a)
    (access : ∀ i j, U i → G.adj i j → Arm G U x j) :
    ∃ i T, G.adj x i ∧ Path G.adj i b T ∧ Good M T ∧
      (∀ j, T.v j → P.v j ∨ U j) ∧
      (i=a ∨ U i ∨ ∃ u, U u ∧ G.adj u i) ∧
      ((∀ j, P.v j → T.v j) ∨ ∃ u v W, U u ∧ G.adj u v ∧ Path G.adj v b W ∧
        ∀ j, W.v j → T.v j) := by
  have aux : ∀ {c Q}, Path G.adj c b Q → Good M Q → Apart U Q.v → Arm G U x c →
      ∃ i T, G.adj x i ∧ Path G.adj i b T ∧ Good M T ∧
        (∀ j, T.v j → Q.v j ∨ U j) ∧ (i=c ∨ U i) ∧ ∀ j, Q.v j → T.v j := by
    intro c Q q g d h
    cases h with
    | direct e => exact ⟨_,_,e,q,g,fun _ m => .inl m,.inl rfl,fun _ m => m⟩
    | @via u v L e l vc s =>
      have z : Good M L := fun _ me => .inr
        ⟨fun t => avoid _ (s _ t) ⟨_,me,.inl rfl⟩,fun t => avoid _ (s _ t) ⟨_,me,.inr rfl⟩⟩
      exact ⟨_,_,e,l.join q vc (fun _ m => d _ (s _ m)),glue_good z g _ _,
        fun _ m => (Or.imp_left (s _) m).symm,.inr (s _ l.ends.1),fun _ m => .inr m⟩
  by_cases t : Apart U P.v
  · obtain ⟨_,_,e,q,g,s,i,k⟩ := aux p good t arm
    exact ⟨_,_,e,q,g,s,i.imp_right Or.inl,.inl k⟩
  obtain ⟨i,k,w⟩ : ∃ i, P.v i ∧ U i :=
    Classical.byContradiction (fun no => t (fun _ v h => no ⟨_,h,v⟩))
  obtain ⟨u,v,W,_,m,e,h,g,z,sub⟩ := last_contact p good (fun _ _ => avoid _) k w nb
  obtain ⟨_,_,f,q,y,s,i,l⟩ := aux h g z (access _ _ m e)
  exact ⟨_,_,f,q,y,fun _ m => (s _ m).imp_left (sub _),
    i.elim (fun eq => .inr (.inr ⟨_,m,eq.symm ▸ e⟩)) (fun t => .inr (.inl t)),.inr ⟨_,_,_,m,e,h,l⟩⟩
end LW.Multi
