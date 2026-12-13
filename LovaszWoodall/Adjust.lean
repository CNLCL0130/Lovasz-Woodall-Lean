import LovaszWoodall.Frontiers
namespace LW
variable {n : Nat} {G : Graph n} {P Q : Trace n} {x y s : V n}
  {X B F : List (V n)} {M : Matching n}

/-- Count the successors by successively removing the first vertex.
The next recursive call can never use its first vertex as a successor. -/
theorem successor_bound (p : Path G.adj y x P) (nd : X.Nodup) (last : x ∉ X)
    (sub : ∀ w ∈ X, P.v w)
    (step : ∀ w ∈ X, ∀ v U W, Path G.adj y w U → Path G.adj v x W →
      G.adj w v → Apart U.v W.v → P = glue U W w v → v ∈ B) :
    X.length ≤ B.length := by
  induction fuel : P.size using Nat.strongRecOn generalizing P X B y with
  | ind m ih =>
  
  rcases peel p with ⟨rfl,rfl⟩|⟨z,T,t,e,off,rfl⟩
  · cases X with
    | nil => simp
    | cons w L =>
      have h : w = y := sub w (by simp)
      exact (last (by simp [h])).elim
  have sub' : ∀ w ∈ X.erase y, T.v w := by
    intro w hw
    exact Or.resolve_left (sub w (List.mem_of_mem_erase hw))
      (fun eq => (nd.not_mem_erase (a:=y)) ((show w=y from eq) ▸ hw))
  let D := if y ∈ X then B.erase z else B
  have recB : (X.erase y).length ≤ D.length := by
    apply ih T.size (by simp [glue,point] at fuel; omega) (B:=D) t (nd.erase y)
      (fun h => last (List.mem_of_mem_erase h)) sub' _ rfl
    ·
      intro w hw v U W u r a dis eq
      subst T
      have sep : Apart (point y).v U.v := by
        intro i hi h
        exact off (Or.inl ((show i=y from hi) ▸ h))
      have sep' : Apart (glue (point y) U y z).v W.v := by
        intro i hi h
        rcases (show i=y ∨ U.v i from hi) with rfl|l
        · exact off (Or.inr h)
        exact dis _ l h
      have hb := step w (List.mem_of_mem_erase hw) v _ W
        ((Path.one _).join u e sep) r a sep' (glue_assoc _ _ _ _ _ _ _).symm
      have ne : v ≠ z := fun eq => dis _ (eq.symm ▸ u.ends.1) r.ends.1
      simp only [D]; split
      · exact (List.mem_erase_of_ne ne).mpr hb
      exact hb
  by_cases h : y ∈ X
  · have hz := step y h z _ _ (.one y) t e (by
      intro i hi; exact (show i=y from hi).symm ▸ off) rfl
    have pos := List.length_pos_of_mem hz
    simp only [D,if_pos h,List.length_erase_of_mem h,List.length_erase_of_mem hz] at recB
    omega
  simpa only [D,if_neg h,List.erase_of_not_mem h] using recB

def Adjusted (G : Graph n) (P : Trace n) (X F : List (V n)) (s y : V n) :=
  ∃ v Q, Path G.adj y v Q ∧ v ≠ y ∧ G.adj s v ∧ (v ∈ F ∨ v ∈ X) ∧
    (∀ i, Q.v i → P.v i ∨ i ∈ X) ∧
    ∀ f, P.e f → f.1 ∉ X → f.2 ∉ X → Q.e f

/-- Observation 3.6. B may be any list covering the nonneighbors in F.
Only neighbors of X outside U are needed, encoded by 'locality'. -/
theorem adjust36 (p : Path G.adj y x P) (ne : x ≠ y) (fx : x ∈ F)
    (nx : x ∉ X) (ny : y ∉ X) (nd : X.Nodup)
    (complete : ∀ w ∈ X, ∀ v ∈ F, G.adj w v) (sx : ∀ w ∈ X, G.adj s w)
    (locality : ∀ w ∈ X, ∀ v, P.v v → G.adj w v → v ∈ F ∨ v ∈ X)
    (cover : ∀ v ∈ F, ¬ G.adj s v → v ∈ B) (small : B.length ≤ X.length) :
    Adjusted G P X F s y := by
  apply Classical.byContradiction
  intro no
  have bx : x ∈ B := cover x fx (fun a => no
    ⟨_,_,p,ne,a,.inl fx,fun _ h => .inl h,fun _ h _ _ => h⟩)
  have sub : ∀ w ∈ X, P.v w := by
    intro w hw
    apply Classical.byContradiction
    intro off
    have sep : Apart P.v (point w).v := by
      intro i hi eq; exact off ((show i=w from eq) ▸ hi)
    apply no
    refine ⟨w,_,p.join (.one w) (G.sym (complete w hw x fx)) sep,
      fun eq => ny (eq ▸ hw),sx _ hw,.inr hw,?_,fun _ h _ _ => .inl h⟩
    intro i hi
    exact Or.imp_right (fun eq => (show i=w from eq).symm ▸ hw) hi
  have l := successor_bound (B:=B.erase x) p nd nx sub (by
    intro w hw v U W u r e dis eq
    subst P
    have keep : ∀ f, (glue U W w v).e f → f.1 ∉ X → f.2 ∉ X → U.e f ∨ W.e f := by
      intro f h h₁ h₂
      rcases (show U.e f ∨ W.e f ∨ Same f w v from h) with a|a|⟨a,_⟩|⟨_,a⟩
      · exact .inl a
      · exact .inr a
      · exact (h₁ (a.symm ▸ hw)).elim
      · exact (h₂ (a.symm ▸ hw)).elim
    have vx : v ≠ x := by
      intro eq
      subst v
      rcases peel r with ⟨_,rfl⟩|⟨_,_,t,_,off,_⟩
      · apply no
        refine ⟨w,U,u,fun eq => ny (eq ▸ hw),sx _ hw,.inr hw,
          fun _ h => .inl (.inl h),?_⟩
        intro f hf a b
        exact (keep f hf a b).resolve_right (fun h => h)
      exact off t.ends.2
    have m := locality w hw v (.inr r.ends.1) e
    have ns : ¬ G.adj s v := by
      intro a
      apply no
      refine ⟨v,_,u.join (reversePath r) (complete _ hw _ fx) dis,
        fun eq => dis _ (eq.symm ▸ u.ends.1) r.ends.1,a,m,fun _ h => .inl h,?_⟩
      intro f hf b c
      exact (keep f hf b c).imp_right Or.inl
    exact (List.mem_erase_of_ne vx).mpr (cover _ (m.resolve_right (fun h => ns (sx _ h))) ns))
  rw [List.length_erase_of_mem bx] at l
  have := List.length_pos_of_mem bx
  omega
end LW

namespace LW
variable {n : Nat} {G : Graph n} {M : Matching n} {s y z : V n}
  {X F : List (V n)} {f : Edge n}

theorem deficit_set {Y : List (V n)} (h : KConnected G M.length) (size : F.length+Y.length ≤ M.length)
    (sz : s ≠ z) (miss : ¬ G.adj s z) (outside : z ∉ X) (zy : z ∉ Y)
    (ns : s ∉ X) (sy : s ∉ Y)
    (near : ∀ v, G.adj s v → v ∈ X ∨ v ∈ F ∨ v ∈ Y) :
    ∃ B : List (V n), (∀ v ∈ F, ¬ G.adj s v → v ∈ B) ∧ B.length ≤ X.length := by
  classical
  let N := F.filter (fun v => decide (G.adj s v))
  let B := F.filter (fun v => !decide (G.adj s v))
  refine ⟨B,fun v hv no => by simp [B,hv,no],?_⟩
  have eq : N.length+B.length=F.length := by
    unfold N B
    clear size near
    induction F with
    | nil => simp
    | cons w L ih =>
      by_cases a : G.adj s w <;> simp [List.filter_cons,a] <;> omega
  apply Nat.le_of_not_gt
  intro lt
  let D := Y ++ (X ++ N)
  have small : D.length < M.length := by simp only [D,List.length_cons,List.length_append]; omega
  obtain ⟨P,p,avoid⟩ := h.2 D small s z (by simp [D,N,sy,ns,G.ir])
    (by simp [D,N,zy,outside,miss])
  rcases peel p with ⟨a,_⟩|⟨v,T,t,e,_,rfl⟩
  · exact sz a
  apply avoid v (Or.inr t.ends.1)
  simp only [D,List.mem_append,N,List.mem_filter,decide_eq_true_eq]
  rcases near v e with a|a|a
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨a,e⟩)
  exact .inl a

theorem cut_deficit (h : KConnected G M.length) (size : F.length+1 ≤ M.length)
    (sz : s ≠ z) (miss : ¬ G.adj s z) (outside : z ∉ X) (zy : z ≠ y)
    (ns : s ∉ X) (sy : s ≠ y)
    (near : ∀ v, G.adj s v → v ∈ X ∨ v ∈ F ∨ v=y) :
    ∃ B : List (V n), (∀ v ∈ F, ¬ G.adj s v → v ∈ B) ∧ B.length ≤ X.length := by
  exact deficit_set (Y:=[y]) h size sz miss outside (by simp [zy]) ns (by simp [sy])
    (fun v a => (near v a).imp_right (Or.imp_right (by simp)))

/-- Delete the vertex incident with the added edge, using matching
disjointness to preserve every edge other than the given one. -/
theorem forced_tail (mx : Maximal G M) (mat : IsMatching G M)
    (mf : f ∈ M) (orient : Same f s y) (sz : s ≠ z) (miss : ¬ G.adj s z) :
    ∃ T, Path G.adj y z T ∧ ¬ T.v s ∧ ∀ g ∈ M, g ≠ f → T.e g := by
  obtain ⟨C,cy,cov,hit⟩ := forced mx sz miss
  obtain ⟨P,p,rfl⟩ := openEdge cy hit
  change Path _ s z P at p
  rcases peel p with ⟨eq,_⟩|⟨w,T,t,sw,off,rfl⟩
  · exact (sz eq).elim
  have free : ∀ g ∈ M, ¬ Same g s z := by
    intro g m a
    have adj := mat.1 g m
    rcases a with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at adj; exact miss adj
    rw [l,r] at adj; exact miss (G.sym adj)
  have edge : ∀ g ∈ M, T.e g ∨ Same g s w := by
    intro g mg
    have a : (glue (point s) T s w).e g ∨ Same g s z := cov g mg
    exact Or.resolve_left (a.resolve_right (free _ mg)) (fun h => h)
  have sy : G.adj s y := by
    have adj := mat.1 f mf
    rcases orient with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at adj; exact adj
    rw [l,r] at adj; exact G.sym adj
  have wy : w = y := by
    rcases edge f mf with a|a
    · have b := t.inc a
      rcases orient with ⟨l,_⟩|⟨_,l⟩
      · exact (off (l ▸ b.1)).elim
      exact (off (l ▸ b.2)).elim
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rcases orient with ⟨i,j⟩|⟨i,j⟩
    · exact r.symm.trans j
    · exact (G.ir s ((i.symm.trans l) ▸ sy)).elim
    · exact (G.ir s ((j.symm.trans r) ▸ sy)).elim
    · exact l.symm.trans i
  subst w
  refine ⟨T,t.remove_new sz (fun a => off (t.inc a).1),off,?_⟩
  intro g mg ne
  apply (edge g mg).resolve_right
  intro o
  apply ne
  apply same_mat mat mf mg
  rcases orient with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]; exact o
  rw [l,r]; exact flip.mp o

/-- The bridge case of the final adjacency argument of Lemma 4.5. -/
theorem frontier_complete (h : Hyp G M) (mx : Maximal G M)
    (mf : f ∈ M) (orient : Same f s y) (size : F.length+1 ≤ M.length)
    (nd : X.Nodup) (away : ∀ g ∈ M, g.1 ∉ X ∧ g.2 ∉ X)
    (dis : ∀ z ∈ F, z ∉ X) (sf : s ∉ F)
    (complete : ∀ w ∈ X, ∀ v ∈ F, G.adj w v) (sx : ∀ w ∈ X, G.adj s w)
    (locality : ∀ w ∈ X, ∀ v, G.adj w v → v=s ∨ v ∈ F ∨ v ∈ X)
    (near : ∀ v, G.adj s v → v ∈ X ∨ v ∈ F ∨ v=y) :
    ∀ z ∈ F, G.adj s z := by
  intro z hz
  apply Classical.byContradiction
  intro miss
  have sz : s ≠ z := fun eq => sf (eq.symm ▸ hz)
  have sy : G.adj s y := by
    have a := h.mat.1 f mf
    rcases orient with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at a; exact a
    rw [l,r] at a; exact G.sym a
  have zy : z ≠ y := fun eq => miss (eq.symm ▸ sy)
  have ns : s ∉ X := fun hs => G.ir s (sx _ hs)
  have ny : y ∉ X := by
    have d := away f mf
    rcases orient with ⟨_,l⟩|⟨l,_⟩
    · exact l ▸ d.2
    exact l ▸ d.1
  obtain ⟨B,cover,small⟩ := cut_deficit h.conn size sz miss (dis _ hz) zy ns
    (fun eq => G.ir s (eq.symm ▸ sy)) near
  obtain ⟨T,t,off,rest⟩ := forced_tail mx h.mat mf orient sz miss
  obtain ⟨v,Q,q,ne,a,_,sub,keep⟩ := adjust36 t zy hz (dis _ hz) ny nd complete sx
    (fun w hw i hi e => (locality w hw i e).resolve_left (fun eq => off (eq ▸ hi))) cover small
  have sep : Apart (point s).v Q.v := by
    intro i eq hi
    exact (sub s ((show i=s from eq) ▸ hi)).elim off ns
  apply mx.1
  refine ⟨_,⟨_,_,_,(Path.one s).join q sy sep,G.sym a,?_,rfl⟩,?_⟩
  · have := q.size_two ne.symm
    simp only [point,glue]; omega
  intro g mg
  by_cases eq : g=f
  · subst g; exact Or.inl (Or.inr (Or.inr orient))
  exact Or.inl (Or.inr (Or.inl (keep g (rest _ mg eq) (away _ mg).1 (away _ mg).2)))
end LW
