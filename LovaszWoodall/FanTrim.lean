import LovaszWoodall.FanArms
namespace LW.Fan
variable {n : Nat} {G : Graph n} {R : List (V n)} {x r s v a b : V n}
  {P Q U W : Trace n} {X : Region n} {M : Matching n}

def Outside (X : Region n) (f : Edge n) := ¬ X f.1 ∧ ¬ X f.2
def Anchored (X : Region n) (P : Trace n) (a : V n) :=
  ∃ b, P.e (a,b) ∧ ¬ X b

/-- Strip the initial portion up to the first edge with both ends outside X.
Every discarded change of color witnesses strict descent. -/
theorem trim (F : System G x R X) (p : Path G.adj a b P)
    (st : a ∈ R ∨ X a) (ex : ∃ i, P.e i ∧ Outside X i) :
    ∃ s Q, Path G.adj s b Q ∧ s ∈ R ∧ Anchored X Q s ∧
      (∀ i, Q.v i → P.v i) ∧ (∀ e, Q.e e → P.e e) ∧
      (∀ e, P.e e → Outside X e → Q.e e) ∧
      ((∀ i j, P.e (i,j) → F.color i ≠ F.color j → Q.e (i,j)) → F.color a = F.color s) := by
  induction fuel : P.size using Nat.strongRecOn generalizing P a with
  | ind m ih =>
  rcases peel p with ⟨_,rfl⟩|⟨c,T,t,e,na,rfl⟩
  · obtain ⟨_,h,_⟩ := ex; exact False.elim h
  by_cases good : ¬ X a ∧ ¬ X c
  · exact ⟨_,_,p,st.resolve_right good.1,⟨c,.inr (.inr (.inl ⟨rfl,rfl⟩)),good.2⟩,
      fun _ h => h,fun _ h => h,fun _ h _ => h,fun _ => rfl⟩
  have next : c ∈ R ∨ X c := by
    by_cases d : X c
    · exact .inr d
    exact .inl (F.boundary.2 _ (Classical.byContradiction (fun h => good ⟨h,d⟩)) _ e d)
  have carry : ∀ f, (glue (point a) T a c).e f → Outside X f → T.e f := by
    intro f h o
    rcases (show False ∨ T.e f ∨ Same f a c from h) with h|h|⟨l,r⟩|⟨l,r⟩
    · contradiction
    · exact h
    · exact (good ⟨l ▸ o.1,r ▸ o.2⟩).elim
    exact (good ⟨r ▸ o.2,l ▸ o.1⟩).elim
  obtain ⟨f,h,o⟩ := ex
  obtain ⟨s,Q,q,ms,anchor,sub,k,l,d⟩ := ih T.size (by simp [glue,point] at fuel; omega)
    t next ⟨f,carry _ h o,o⟩ rfl
  refine ⟨_,_,q,ms,anchor,fun i m => .inr (sub i m),fun i m => .inr (.inl (k i m)),
    fun i m u => l i (carry i m u) u,?_⟩
  intro keep
  have eq : F.color a = F.color c := by
    apply Classical.byContradiction
    intro ne
    exact na (sub _ (q.inc (keep a c (.inr (.inr (.inl ⟨rfl,rfl⟩))) ne)).1)
  exact eq.trans (d (fun i j m => keep i j (.inr (.inl m))))

theorem split_vertex (p : Path G.adj a b P) (m : P.v v) (ne : v ≠ b) :
    ∃ c U W, Path G.adj a v U ∧ Path G.adj c b W ∧ G.adj v c ∧
      Apart U.v W.v ∧ P=glue U W v c := by
  induction fuel : P.size using Nat.strongRecOn generalizing P a with
  | ind z ih =>
  rcases peel p with ⟨rfl,rfl⟩|⟨c,T,t,e,na,rfl⟩
  · exact (ne m).elim
  rcases (show v=a ∨ T.v v from m) with rfl|w
  · exact ⟨_,_,_,.one _,t,e,fun i j h => na ((show i=v from j) ▸ h),rfl⟩
  obtain ⟨j,U,W,u,r,d,sep,rfl⟩ := ih T.size (by simp [glue,point] at fuel; omega) t w rfl
  have l : Apart (point a).v U.v := by
    intro i k h; exact na (.inl ((show i=a from k) ▸ h))
  refine ⟨_,_,_,(Path.one a).join u e l,r,d,?_,(glue_assoc _ _ _ _ _ _ _).symm⟩
  intro i h k
  rcases (show i=a ∨ U.v i from h) with eq|m
  · exact na (.inr (eq ▸ k))
  exact sep i m k

/-- The part of an arm up to its first contact with the path. -/
inductive Link (G : Graph n) (P : Trace n) (c : V n → V n) (r b : V n) : Prop
| direct : G.adj r b → Link G P c r b
| via {i j Q} : Path G.adj i j Q → G.adj r i → G.adj j b →
    Apart Q.v P.v → (∀ z, Q.v z → c z = r) → Link G P c r b

theorem contact (F : System G x R X) (mr : r ∈ R) (hx : P.v x) :
    ∃ v, P.v v ∧ (v=x ∨ (X v ∧ F.color v=r)) ∧ Link G P F.color r v := by
  obtain ⟨w,Q,q,e,sub⟩ := F.arm r mr
  rcases peel q with ⟨eq,_⟩|⟨i,T,t,ri,off,rfl⟩
  · subst w; exact ⟨_,hx,.inl rfl,.direct e⟩
  have aux : ∀ {i T}, Path G.adj i w T → G.adj r i →
      (∀ z, T.v z → X z ∧ F.color z=r) →
      ∃ v, P.v v ∧ (v=x ∨ (X v ∧ F.color v=r)) ∧ Link G P F.color r v := by
    intro a A u ra col
    by_cases pa : P.v a
    · exact ⟨_,pa,.inr (col _ u.ends.1),.direct ra⟩
    have first : ∀ {j k B}, Path G.adj j k B → ¬ P.v j → ¬ Apart B.v P.v →
        ∃ z v L, Path G.adj j z L ∧ G.adj z v ∧ P.v v ∧ B.v v ∧
          (∀ i, L.v i → B.v i) ∧ Apart L.v P.v := by
      intro j k B l
      induction l with
      | one => exact fun n h => (h (fun z e m => n ((show z=_ from e) ▸ m))).elim
      | @join d f g h U W s w fg sep left right =>
        intro nd m
        by_cases dis : Apart U.v P.v
        · by_cases pg : P.v g
          · exact ⟨_,_,_,s,fg,pg,.inr w.ends.1,fun _ t => .inl t,dis⟩
          obtain ⟨z,v,L,p,e,pv,wv,k,b⟩ := right pg
            (fun t => m (fun i l => Or.elim l (dis _) (t _)))
          exact ⟨_,_,_,s.join p fg (fun i l a => sep i l (k i a)),e,pv,.inr wv,
            fun i l => Or.imp_right (k i) l,fun i l => Or.elim l (dis _) (b _)⟩
        obtain ⟨z,v,L,p,e,pv,wv,k,b⟩ := left nd dis
        exact ⟨_,_,_,p,e,pv,.inl wv,fun i l => .inl (k i l),b⟩
    by_cases dis : Apart A.v P.v
    · exact ⟨_,hx,.inl rfl,.via u ra e dis (fun z h => (col z h).2)⟩
    obtain ⟨z,v,L,l,d,pv,av,k,b⟩ := first u pa dis
    exact ⟨_,pv,.inr (col _ av),.via l ra d b (fun i m => (col i (k i m)).2)⟩
  exact aux t ri (fun z hz => ⟨(sub z (.inr hz)).2.2.resolve_left (fun eq => off (eq ▸ hz)),
    (sub z (.inr hz)).2.1⟩)
end LW.Fan
