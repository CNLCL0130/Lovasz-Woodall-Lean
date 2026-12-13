import LovaszWoodall.Joint46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {g : Edge n} {x y a b u v i j : V n}

def Has (S : Scene n) (x : V n) := ∃ i, OnSegment S.G S.M S.C x i ∧ S.Common i
noncomputable def weight (S : Scene n) (x : V n) :=
  if S.Common x then 0 else if S.Has x then 2 else 1

theorem Has.move (h : S.Has x) (s : OnSegment S.G S.M S.C x y) : S.Has y := by
  obtain ⟨_,m,t⟩ := h
  exact ⟨_,segment_chain S.o.1 s m,t⟩

theorem Common.has (h : S.Common x) : S.Has x := ⟨_,segment_self h.1,h⟩

theorem row_sum (L : List (Cell S)) (nd : (ends L).Nodup) :
    2*L.length ≤ ((ends L).map S.weight).sum := by
  induction L with
  | nil => simp [ends,pairsEnds]
  | cons r L ih =>
    change (r.a::r.b::ends L).Nodup at nd
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have ne : r.a ≠ r.b := fun e => n (List.mem_cons.mpr (.inl e))
    have t := ih (List.nodup_cons.mp m).2
    have s := r.seg S.o.1 r.p.ends.1 r.p.ends.2
    have l : 2 ≤ S.weight r.a + S.weight r.b := by
      by_cases a : S.Common r.a
      · have b : ¬ S.Common r.b := fun h => ne (a.only S.core.1.left (h.2 _ S.core.1.left) s)
        simp [weight,a,b,a.has.move s]
      by_cases b : S.Common r.b
      · simp [weight,a,b,b.has.move (seg_sym S.o.1 s)]
      simp only [weight,if_neg a,if_neg b]; split <;> split <;> omega
    change 2*(L.length+1) ≤ S.weight r.a + (S.weight r.b + ((ends L).map S.weight).sum)
    omega

theorem edge_sum (F : V n → Nat) (g : Edge n) (M : Matching n)
    (le : ∀ i ∈ M, i ≠ g → F i.1 + F i.2 ≤ 2) :
    ((usedEnds g M).map F).sum ≤ (usedEnds g M).length ∧
      (((usedEnds g M).map F).sum = (usedEnds g M).length →
        ∀ i ∈ M, i ≠ g → F i.1 + F i.2 = 2) := by
  induction M with
  | nil => simp [usedEnds]
  | cons i M ih =>
    obtain ⟨l,h⟩ := ih (fun j m => le _ (List.mem_cons_of_mem _ m))
    by_cases e : i=g
    · subst i
      simp only [usedEnds,List.flatMap_cons,if_pos rfl,List.nil_append] at *
      refine ⟨l,?_⟩
      intro eq j m n
      exact h eq _ ((List.mem_cons.mp m).resolve_left n) n
    have t := le _ (List.mem_cons_self ..) e
    have eq : usedEnds g (i::M) = i.1::i.2::usedEnds g M := by simp [usedEnds,e]
    rw [eq]; simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by omega,?_⟩
    intro s j m n
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact h (by omega) j m n

theorem port (cx : S.C.v x) (no : ¬ S.Common x) :
    ∃ i a, i ≠ x ∧ OnSegment S.G S.M S.C x i ∧ S.D a ∧ S.G.adj a i := by
  obtain ⟨L,len,all,_⟩ := rows S
  obtain ⟨T⟩ := allocate S L
  have t := tight T len all
  obtain ⟨r,m,v⟩ := all x cx
  by_cases big : Big S r
  · obtain ⟨a,d,i,j,ne,l,k,p,q⟩ := big
    by_cases h : i=x
    · exact ⟨j,a,fun e => ne (h.trans e.symm),r.seg S.o.1 v k,d,t.adj d q⟩
    exact ⟨i,a,h,r.seg S.o.1 v l,d,t.adj d p⟩
  obtain ⟨i,h,vi⟩ := T.single r m big
  have z : S.Common i := ⟨T.valid _ h,fun b db =>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr h))))⟩
  exact ⟨i,_,fun e => no (e ▸ z),r.seg S.o.1 v vi,S.core.1.left,z.2 _ S.core.1.left⟩

theorem cannot (min : FixedMin S.G S.M S.f S.C) (mg : g ∈ S.M) (e : S.C.e g)
    (l : ¬ S.Common g.1) (r : ¬ S.Common g.2) : ¬ S.Has g.1 ∧ ¬ S.Has g.2 := by
  obtain ⟨x,a,nx,sx,da,ax⟩ := port (S.o.1.inc e).1 l
  obtain ⟨y,b,ny,sy,db,by'⟩ := port (S.o.1.inc e).2 r
  obtain ⟨d⟩ := strip mg e sx sy nx ny
  constructor
  · rintro ⟨i,s,h⟩
    have eq := h.only da ax (segment_chain S.o.1 s sx)
    subst i
    obtain ⟨c,dc,n⟩ := S.other b
    obtain ⟨t⟩ := d.swap dc db n (h.2 _ dc) by'
    exact (t.no_common min).1 h
  rintro ⟨i,s,h⟩
  have eq := h.only db by' (segment_chain S.o.1 s sy)
  subst i
  obtain ⟨c,dc,n⟩ := S.other a
  obtain ⟨t⟩ := d.swap da dc n.symm ax (h.2 _ dc)
  exact (t.no_common min).2 h

theorem edge_has (min : FixedMin S.G S.M S.f S.C) (mg : g ∈ S.M) (e : S.C.e g) :
    S.Has g.1 ↔ S.Has g.2 := by
  have bound : ∀ i ∈ S.M, i ≠ S.f → S.weight i.1 + S.weight i.2 ≤ 2 := by
    intro i m n
    have z : S.C.e i := Classical.byContradiction (fun h => n (S.o.2.2.2 _ m h))
    by_cases l : S.Common i.1
    · simp only [weight,if_pos l]; split <;> simp <;> split <;> omega
    by_cases r : S.Common i.2
    · simp only [weight,if_neg l,if_pos r]; split <;> omega
    obtain ⟨a,b⟩ := cannot min m z l r
    simp [weight,l,r,a,b]
  obtain ⟨L,len,_,p⟩ := rows S
  have lo := row_sum (S:=S) L (p.nodup_iff.mp (used_nd S.h.mat _))
  obtain ⟨le,h⟩ := edge_sum _ _ _ bound
  rw [← sum_perm (p.map S.weight)] at lo
  have eq := p.length_eq.trans (ends_len L)
  have w := h (by omega) g mg (fun z => S.o.2.2.1 (z ▸ e))
  by_cases l : S.Common g.1
  · exact iff_of_true l.has (by
      apply Classical.byContradiction; intro n
      have r : ¬ S.Common g.2 := fun t => n t.has
      simp [weight,l,r,n] at w)
  by_cases r : S.Common g.2
  · exact iff_of_true (by
      apply Classical.byContradiction; intro n
      simp [weight,l,r,n] at w) r.has
  exact iff_of_false (cannot min mg e l r).1 (cannot min mg e l r).2

theorem no_common (min : FixedMin S.G S.M S.f S.C) (x : V n) : ¬ S.Common x := by
  intro h
  have step : ∀ i j, S.C.e (i,j) → (S.Has i ↔ S.Has j) := by
    intro i j e
    by_cases f : Free S.M i j
    · have t := cy_adj S.o.1 e
      have v := S.o.1.inc e
      have d : Apart (point i).v (point j).v := fun z a b =>
        S.G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
      have s : OnSegment S.G S.M S.C i j :=
        ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ d⟩
      exact ⟨fun k => k.move s,fun k => k.move (seg_sym S.o.1 s)⟩
    have m : ∃ g ∈ S.M, Same g i j := Classical.byContradiction
      (fun n => f (fun g mg o => n ⟨g,mg,o⟩))
    obtain ⟨g,mg,o⟩ := m
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge_has min mg e
    exact (edge_has min mg (reverse_cycle S.o.1 e)).symm
  have go : ∀ {a b P}, Path S.G.adj a b P → (∀ f, P.e f → S.C.e f) →
      ∀ i, P.v i → (S.Has a ↔ S.Has i) := by
    intro a b P p
    induction p with
    | one => intro e i m; rw [show i=_ from m]
    | @join a b c d U W l r _ _ ih jh =>
      intro sub i m
      have t := ih (fun _ k => sub _ (.inl k))
      rcases (show U.v i ∨ W.v i from m) with v|v
      · exact t _ v
      exact (t _ l.ends.2).trans ((step b c (sub _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).trans
        (jh (fun _ k => sub _ (.inr (.inl k))) _ v))
  obtain ⟨a,b,P,p,_,_,eq⟩ := S.o.1
  have all : ∀ i, S.C.v i → S.Has i := by
    have t := go p (by rw [eq]; exact fun _ m => .inl m)
    have v := h.1; rw [eq] at v
    intro i m; rw [eq] at m
    exact (t _ m).mp ((t _ v).mpr h.has)
  obtain ⟨z,m,only⟩ := private_mark S.core.1.left
  obtain ⟨j,s,k⟩ := all z (marked m.1)
  have e := k.only S.core.1.left (adjacent_mark S.core.1.left m.1) (seg_sym S.o.1 s)
  subst j
  exact S.ne (only _ S.core.1.right (k.2 _ S.core.1.right)).symm

theorem no_shared_two (min : FixedMin S.G S.M S.f S.C) (two : (enum S.D).length=2) :
    ¬ Shared S.G S.f := by
  have p := Tight.pair_of_two (S:=S) two
  rintro ⟨i,l,r⟩
  by_cases h : S.C.v i
  · exact no_common min i ⟨h,fun _ m => (p.2.2.2 _ m).elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r)⟩
  have di : ¬ S.D i := fun m => (p.2.2.2 _ m).elim
    (fun e => S.G.ir i (e ▸ l)) (fun e => S.G.ir i (e ▸ r))
  have w : S.area S.f.1 i := .inl (Board.touch_near (H:=S.aux) ⟨h,di⟩ (S.G.sym l))
  rcases loc p.1 w (S.G.sym r) with e|m|k
  · exact p.2.2.1 e.symm
  · exact S.core.1.off _ p.2.1 (marked m.1)
  exact not_core k p.2.1
#print axioms no_shared_two
end LW.Block.Scene
