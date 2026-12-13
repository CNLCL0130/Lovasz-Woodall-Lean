import LovaszWoodall.BlockCuts
namespace LW.Block
open HopOne Classical
variable {n : Nat} {G : Graph n} {M : Matching n} {C P Q : Trace n}
  {a b c d x y : V n} {f : Edge n} {D : Region n}

theorem perm_of_inclusion {L R : List (V n)} (h : L.Nodup)
    (sub : ∀ i ∈ L, i ∈ R) (len : R.length ≤ L.length) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    have : R.length=0 := by simpa using len
    rw [List.eq_nil_of_length_eq_zero this]
  | cons i L ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp h
    have m := sub _ (List.mem_cons_self ..)
    have p := ih (R:=R.erase i) nd (by
      intro j mj
      exact (List.mem_erase_of_ne (show j ≠ i from fun e => off (e ▸ mj))).mpr
        (sub _ (List.mem_cons_of_mem _ mj))) (by
      rw [List.length_erase_of_mem m]; simp only [List.length_cons] at len; omega)
    exact (p.cons i).trans (List.perm_cons_erase m).symm

structure Row (G : Graph n) (M : Matching n) (C : Trace n) where
  a : V n
  b : V n
  P : Trace n
  p : Path G.adj a b P
  inside : ∀ i, P.v i → C.v i
  street : ∀ i, P.e i → Street M C i

def Row.ends (r : Row G M C) := (r.a,r.b)
def ends (L : List (Row G M C)) := pairsEnds (L.map Row.ends)
theorem ends_len (L : List (Row G M C)) : (ends L).length = 2*L.length := by
  induction L with
  | nil => simp [ends,pairsEnds]
  | cons r L ih =>
    change (r.a::r.b::ends L).length=_
    simp only [List.length_cons]; omega

theorem ends_append (L K : List (Row G M C)) : ends (L++K) = ends L ++ ends K := by
  simp [ends,pairsEnds]

theorem score_cut (u : Path G.adj a b P) (w : Path G.adj c d Q) (off : Apart P.v Q.v)
    (mf : f ∈ M) (o : Same f b c) :
    score P M + score Q M < score (glue P Q b c) M := by
  have bound : ∀ L, score P L + score Q L ≤ score (glue P Q b c) L ∧
      (f ∈ L → score P L + score Q L < score (glue P Q b c) L) := by
    intro L
    induction L with
    | nil => simp [score]
    | cons e L ih =>
      have le : (if P.e e then 1 else 0) + (if Q.e e then 1 else 0) ≤
          if (glue P Q b c).e e then 1 else 0 := by
        by_cases m : P.e e
        · have t : ¬ Q.e e := fun k => off _ (u.inc m).1 (w.inc k).1
          simp [m,t,glue]
        by_cases t : Q.e e <;> simp [glue,m,t]
      simp only [score,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro (rfl|m)
      · have t : ¬ P.e f := by
          intro m
          rcases o with ⟨_,r⟩|⟨r,_⟩
          · exact off _ (r ▸ (u.inc m).2) w.ends.1
          exact off _ (r ▸ (u.inc m).1) w.ends.1
        have s : ¬ Q.e f := by
          intro m
          rcases o with ⟨l,_⟩|⟨_,l⟩
          · exact off _ u.ends.2 (l ▸ (w.inc m).1)
          exact off _ u.ends.2 (l ▸ (w.inc m).2)
        have e : (glue P Q b c).e f := .inr (.inr o)
        rw [if_neg t,if_neg s,if_pos e]; omega
      have := ih.2 m; omega
  exact (bound M).2 mf

theorem path_rows (p : Path G.adj a b P) (sub : ∀ i, P.v i → C.v i)
    (edge : ∀ i, P.e i → C.e i) :
    ∃ L : List (Row G M C), L.length ≤ score P M+1 ∧ (∀ i, P.v i → ∃ r ∈ L, r.P.v i) ∧
      a ∈ ends L ∧ b ∈ ends L ∧ ∀ i ∈ M, P.e i → i.1 ∈ ends L ∧ i.2 ∈ ends L := by
  induction fuel : P.size using Nat.strongRecOn generalizing P a b with
  | ind z ih =>
  by_cases hit : ∃ f ∈ M, P.e f
  · obtain ⟨f,mf,hf⟩ := hit
    obtain ⟨x,y,U,W,o,u,w,d,rfl⟩ := splitEdge p hf
    have := u.size_pos
    have := w.size_pos
    simp only [glue] at fuel
    obtain ⟨L,l,cl,al,xl,el⟩ := ih U.size (by omega) u (fun _ m => sub _ (.inl m))
      (fun _ m => edge _ (.inl m)) rfl
    obtain ⟨R,r,cr,yr,br,er⟩ := ih W.size (by omega) w (fun _ m => sub _ (.inr m))
      (fun _ m => edge _ (.inr (.inl m))) rfl
    refine ⟨L++R,?_,?_,?_⟩
    · have := score_cut u w d mf o
      rw [List.length_append]; omega
    · intro i m
      rcases (show U.v i ∨ W.v i from m) with m|m
      · obtain ⟨s,h,t⟩ := cl _ m
        exact ⟨_,List.mem_append.mpr (.inl h),t⟩
      obtain ⟨s,h,t⟩ := cr _ m
      exact ⟨_,List.mem_append.mpr (.inr h),t⟩
    simp only [ends_append,List.mem_append]
    refine ⟨.inl al,.inr br,?_⟩
    intro i mi e
    rcases (show U.e i ∨ W.e i ∨ Same i x y from e) with m|m|⟨s,t⟩|⟨s,t⟩
    · exact ⟨.inl (el _ mi m).1,.inl (el _ mi m).2⟩
    · exact ⟨.inr (er _ mi m).1,.inr (er _ mi m).2⟩
    · rw [s,t]; exact ⟨.inl xl,.inr yr⟩
    rw [s,t]; exact ⟨.inr yr,.inl xl⟩
  have no : ∀ i, P.e i → Street M C i := by
    intro i e
    refine ⟨edge _ e,?_⟩
    intro f mf o
    apply hit
    rcases o with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨_,mf,(Prod.ext l r : f=i).symm ▸ e⟩
    refine ⟨f,mf,?_⟩
    rw [show f=(i.2,i.1) from Prod.ext l r]
    exact path_flip_edge p (show P.e (i.1,i.2) from e)
  let t : Row G M C := ⟨a,b,P,p,sub,no⟩
  exact ⟨[t],by simp,fun i m => ⟨t,by simp,m⟩,List.mem_cons_self ..,
    List.mem_cons_of_mem _ (List.mem_cons_self ..),fun _ m k => (hit ⟨_,m,k⟩).elim⟩

theorem rows (S : Scene n) :
    ∃ L : List (Row S.G S.M S.C), L.length = score S.C S.M ∧
      (∀ i, S.C.v i → ∃ r ∈ L, r.P.v i) ∧ (usedEnds S.f S.M).Perm (ends L) := by
  obtain ⟨g,mg,hit⟩ := S.hit
  obtain ⟨T,p,eq⟩ := openEdge S.o.1 hit
  have sz : 3 ≤ T.size := by
    have s : 3 ≤ S.C.size := by obtain ⟨_,_,_,_,_,l,e⟩ := S.o.1; rw [e]; exact l
    rw [eq] at s; exact s
  have nt : ¬ T.e g := by
    intro e
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
    · contradiction
    have t := path_unique p (show (glue (point g.1) Q g.1 z).e (g.1,g.2) from e)
      (y:=z) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    subst z
    rcases peel q with ⟨_,rfl⟩|⟨_,_,t,_,no,_⟩
    · simp [glue,point] at sz
    exact no t.ends.2
  have sub : ∀ i, T.e i → S.C.e i := by rw [eq]; exact fun _ h => .inl h
  obtain ⟨le,strict⟩ := score_mono (M:=S.M) (fun i _ => sub i)
  have lt : score T S.M < score S.C S.M :=
    Nat.lt_of_le_of_ne le (fun e => nt (strict e g mg hit))
  obtain ⟨L,l,c,a,b,k⟩ := path_rows p (C:=S.C) (by rw [eq]; exact fun _ m => m) sub
  have inc : ∀ i ∈ usedEnds S.f S.M, i ∈ ends L := by
    intro i m
    obtain ⟨e,me,ne,h⟩ := used_mem.mp m
    have he : S.C.e e := Classical.byContradiction (fun n => ne (S.o.2.2.2 e me n))
    rw [eq] at he
    have both : e.1 ∈ ends L ∧ e.2 ∈ ends L := by
      rcases (show T.e e ∨ Same e g.1 g.2 from he) with z|⟨u,v⟩|⟨u,v⟩
      · exact k _ me z
      · rw [u,v]; exact ⟨a,b⟩
      rw [u,v]; exact ⟨b,a⟩
    exact h.elim (fun t => t.symm ▸ both.1) (fun t => t.symm ▸ both.2)
  have := used_len (matching_nd S.h.mat) S.mf
  have := S.one
  have := ends_len L
  have perm := perm_of_inclusion (used_nd S.h.mat S.f) inc (by omega)
  have := perm.length_eq
  exact ⟨L,by omega,fun i m => c i (by rw [eq] at m; exact m),perm⟩
end LW.Block
