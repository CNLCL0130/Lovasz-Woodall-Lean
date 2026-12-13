import LovaszWoodall.LovaszWoodall
namespace LW
variable {n : Nat} {G : Graph n} {P Q L : Trace n} {a b c d x y : V n}

theorem reversePath (p : Path G.adj a b P) : Path G.adj b a P := by
  induction p with
  | one => exact .one _
  | @join a b c d U W p q e dis i j =>
    have eq : glue U W b c = glue W U c b := by
      unfold glue
      congr 1
      · funext z
        exact propext or_comm
      · funext f
        rw [flip (e := f) (a := b) (b := c), or_left_comm]
      · exact Nat.add_comm _ _
    rw [eq]
    exact .join j i (G.sym e) dis.symm

/- The pieces are oriented before rotation: P runs from a to b,
   Q from c to d. The joining route a,x,...,y,c avoids both.
   P and Q can also be the old path and an opened separate cycle.
   Direct joins and routes with internal vertices are distinguished. -/
inductive Bypass (G : Graph n) (P Q : Trace n) (a c : V n) : Prop
| edge : G.adj a c → Bypass G P Q a c
| via {x y L} : Path G.adj x y L → G.adj a x → G.adj y c →
    Apart L.v P.v → Apart L.v Q.v → Bypass G P Q a c

def Joined (G : Graph n) (P Q : Trace n) (a c : V n) (T : Trace n) :=
  (G.adj a c ∧ T = glue P Q a c) ∨
  ∃ x y L, Path G.adj x y L ∧ G.adj a x ∧ G.adj y c ∧
    Apart L.v P.v ∧ Apart L.v Q.v ∧ T = glue (glue P L a x) Q y c

theorem rotate_keep (p : Path G.adj a b P) (q : Path G.adj c d Q)
    (dis : Apart P.v Q.v) (h : Bypass G P Q a c) :
    ∃ T, Path G.adj b d T ∧ (∀ f, P.e f ∨ Q.e f → T.e f) ∧
      (∀ z, P.v z ∨ Q.v z → T.v z) ∧ Joined G P Q a c T := by
  cases h with
  | edge e =>
    refine ⟨_,(reversePath p).join q e dis,?_,(fun _ h => h),Or.inl ⟨e,rfl⟩⟩
    intro f hf
    exact Or.imp_right Or.inl hf
  | @via x y L r e t s u =>
    have v : Apart (glue P L a x).v Q.v := by
      intro z hz hq
      exact Or.elim hz (fun hp => dis z hp hq) (fun hl => u z hl hq)
    refine ⟨_,((reversePath p).join r e s.symm).join q t v,?_,?_,Or.inr ⟨x,y,L,r,e,t,s,u,rfl⟩⟩
    · intro f hf
      exact Or.imp Or.inl Or.inl hf
    · intro z hz
      exact Or.imp_left Or.inl hz

theorem extend_pair (p : Path G.adj a b P) (e : G.adj c d)
    (hc : ¬ P.v c) (hd : ¬ P.v d)
    (h : Bypass G P (glue (point c) (point d) c d) a c) :
    ∃ T, Path G.adj b d T ∧ T.e (c,d) ∧ ∀ f, P.e f → T.e f := by
  have sep : Apart (point c).v (point d).v := by
    intro z u v
    have eq : c = d := Eq.trans (Eq.symm u) v
    rw [eq] at e
    exact G.ir d e
  have dis : Apart P.v (glue (point c) (point d) c d).v := by
    intro z hz t
    change z = c ∨ z = d at t
    rcases t with rfl|rfl <;> contradiction
  obtain ⟨T,q,m,_⟩ := rotate_keep p ((Path.one c).join (.one d) e sep) dis h
  exact ⟨T,q,m _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),fun f u => m f (Or.inl u)⟩

namespace Hop
/- A member is specified by its equivalence class and position along it.
   The two ends of an auxiliary matching edge are both interior when marked. -/
structure System (n : Nat) where
  piece : V n → Nat
  pos : V n → Nat
  pair : Nat → Prop
  next : Rel n
  seed : Bool → Region n

variable {H : System n}
def Interior (H : System n) (U : Region n) (v : V n) :=
  ∃ l r, U l ∧ U r ∧ H.piece l = H.piece v ∧ H.piece r = H.piece v ∧
    H.pos l < H.pos r ∧ (H.pair (H.piece v) ∨ H.pos l < H.pos v ∧ H.pos v < H.pos r)

def Layer (H : System n) (s : Bool) : Nat → Region n
  | 0 => H.seed s
  | i+1 => fun u => Layer H s i u ∨ ∃ v, Interior H (Layer H s i) v ∧ H.next u v

def Reached (H : System n) (s : Bool) (v : V n) := ∃ i, Layer H s i v
def First (H : System n) (s : Bool) (i : Nat) (u : V n) :=
  Layer H s i u ∧ ∀ j, j < i → ¬ Layer H s j u

theorem mono {i j : Nat} {s : Bool} (ij : i ≤ j) (h : Layer H s i a) :
    Layer H s j a := by
  induction ij with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem first {s : Bool} {i : Nat} (h : Layer H s i a) :
    ∃ j, j ≤ i ∧ First H s j a := by
  induction i with
  | zero => exact ⟨0,by omega,h,by intro j hj; omega⟩
  | succ i ih =>
    by_cases u : Layer H s i a
    · obtain ⟨j,l,r⟩ := ih u
      exact ⟨j,by omega,r⟩
    · exact ⟨i+1,by omega,h,fun j l k => u (mono (by omega) k)⟩

theorem origin {s : Bool} {i : Nat} (h : First H s (i+1) a) :
    ∃ v, Interior H (Layer H s i) v ∧ H.next a v := by
  exact Or.resolve_left h.1 (h.2 i (by omega))

/- Minimize over both failures (i) and (ii), including the reversed case. -/
def Direct (H : System n) (x y : V n) := H.piece x = H.piece y ∧ x ≠ y
def Extra (H : System n) (x y : V n) :=
  ∃ z w, H.pair (H.piece x) ∧ Direct H x z ∧
    ¬ Reached H true z ∧ ¬ Reached H false z ∧
    H.next z w ∧ H.piece x ≠ H.piece w ∧ Direct H w y
def Bad (H : System n) (x y : V n) :=
  Direct H x y ∨ Extra H x y ∨ Extra H y x
def Failure (H : System n) (k : Nat) :=
  ∃ x y i j, Layer H true i x ∧ Layer H false j y ∧ Bad H x y ∧ i+j = k

theorem separate {i j : Nat} (small : ∀ k, k < i+1+j → ¬ Failure H k)
    (u : Interior H (Layer H true i) a) (v : Layer H false j b) :
    H.piece a ≠ H.piece b := by
  intro eq
  obtain ⟨l,r,hl,hr,el,er,lt,_⟩ := u
  apply small (i+j) (by omega)
  by_cases ne : l = b
  · subst b
    exact ⟨r,l,i,j,hr,v,Or.inl ⟨er.trans (eq),fun e => by subst r; omega⟩,rfl⟩
  · exact ⟨l,b,i,j,hl,v,Or.inl ⟨el.trans eq,ne⟩,rfl⟩

/- Either orientation of a segment is allowed via the coordinate function p.
   No lower-level interval can start to the left of the pivot after this choice. -/
theorem pivot (p : V n → Nat) (s : Bool) (v : V n) (i : Nat)
    (has : ∃ w, H.piece w = H.piece v ∧ p w < p v ∧ Layer H s i w) :
    ∃ w j, H.piece w = H.piece v ∧ p w < p v ∧ j ≤ i ∧ First H s j w ∧
      ∀ z k, H.piece z = H.piece v → Layer H s k z → k < j → p v ≤ p z := by
  induction i with
  | zero =>
    obtain ⟨w,e,t,h⟩ := has
    exact ⟨w,0,e,t,by omega,⟨h,by intro j hj; omega⟩,by intros; omega⟩
  | succ i ih =>
    by_cases old : ∃ w, H.piece w = H.piece v ∧ p w < p v ∧ Layer H s i w
    · obtain ⟨w,j,e,t,l,f,u⟩ := ih old
      exact ⟨w,j,e,t,by omega,f,u⟩
    obtain ⟨w,e,t,h⟩ := has
    refine ⟨w,i+1,e,t,by omega,⟨h,?_⟩,?_⟩
    · intro k lt m
      exact old ⟨w,e,t,mono (by omega) m⟩
    · intro z k eq m lt
      exact Nat.le_of_not_gt (fun g => old ⟨z,eq,g,mono (by omega) m⟩)

/- For an outside component, its footprint D in the auxiliary graph
   is a clique. A seed reached through that component marks all of D. -/
def Footprint (H : System n) (D : Region n) :=
  ∀ x y, D x → D y → x ≠ y → H.next x y
def Touch (H : System n) (D : Region n) (s : Bool) (r : Nat) :=
  (∀ z, D z → H.seed s z) ∨
    ∃ k z, k < r ∧ D z ∧ Interior H (Layer H s k) z

theorem touch_layer {D : Region n} {s : Bool} {r : Nat}
    (cl : Footprint H D) (da : D a) (t : Touch H D s r) :
    Layer H s r a ∨ ∃ k, k < r ∧ Interior H (Layer H s k) a := by
  rcases t with seed|⟨k,z,l,hz,u⟩
  · exact Or.inl (mono (i := 0) (Nat.zero_le _) (seed _ da))
  by_cases eq : a = z
  · subst z; exact Or.inr ⟨k,l,u⟩
  · exact Or.inl (mono (i := k+1) l (Or.inr ⟨z,u,cl _ _ da hz eq⟩))

theorem safe_component {i j r t : Nat} {D : Region n}
    (small : ∀ k, k < i+1+j → ¬ Failure H k)
    (u : First H true (i+1) a) (mid : Interior H (Layer H true i) b)
    (free : ∀ k, k < i → ¬ Interior H (Layer H true k) a)
    (ri : r ≤ i) (tj : t ≤ j) (cl : Footprint H D) (da : D a) (db : D b) :
    ¬ Touch H D true r ∧ ¬ Touch H D false t := by
  constructor
  · intro h
    rcases touch_layer cl da h with l|⟨k,p,e⟩
    · exact u.2 r (by omega) l
    · exact free k (by omega) e
  · intro h
    rcases touch_layer cl db h with l|⟨k,p,x,y,hx,_,eq,_⟩
    · exact separate small mid (mono tj l) rfl
    · exact separate small mid (mono (j := j) (by omega) hx) eq.symm

theorem clean_extra {D : Region n}
    (cl : Footprint H D) (da : D a) (na : ¬ Reached H true a)
    (nb : ¬ Reached H false a) (mate : ∀ z, H.piece z = H.piece a → z = a ∨ z = b)
    (s : Bool) (r : Nat) : ¬ Touch H D s r := by
  intro t
  have no : ¬ Reached H s a := by cases s <;> assumption
  rcases touch_layer cl da t with l|⟨k,_,x,y,hx,hy,ex,ey,lt,_⟩
  · exact no ⟨_,l⟩
  · rcases mate x ex with e|e
    · exact no ⟨k,e ▸ hx⟩
    rcases mate y ey with g|g
    · exact no ⟨k,g ▸ hy⟩
    rw [e,g] at lt
    exact Nat.lt_irrefl _ lt

/- The invariant can also describe a separate cycle and reserved components.
   The local cut requirement is NOT proved for the manuscript's invariant. -/
abbrev Inv (n : Nat) := Bool → Nat → Nat → V n → V n → Trace n → Prop
variable {I : Inv n} {M : Matching n} {C : Trace n}
def State (G : Graph n) (H : System n) (I : Inv n) (s : Bool)
    (i j : Nat) (a b : V n) (P : Trace n) :=
  Path G.adj a b P ∧ First H s i a ∧ First H (!s) j b ∧ I s i j a b P

def LocalCut (G : Graph n) (H : System n) (I : Inv n) :=
  ∀ s i j a b P, State G H I s (i+1) j a b P →
    ∀ v, Interior H (Layer H s i) v → H.next a v →
    ∃ w k U W, k ≤ i ∧ First H s k w ∧ Apart U.v W.v ∧
      ((Path G.adj a w U ∧ Path G.adj v b W ∧ Bypass G U W a v) ∨
       (Path G.adj v w U ∧ Path G.adj a b W ∧ Bypass G U W v a)) ∧
      ∀ T, (Joined G U W a v T ∨ Joined G U W v a T) → Path G.adj w b T → (∀ f, U.e f ∨ W.e f → T.e f) →
        (∀ z, U.v z ∨ W.v z → T.v z) → I s k j w b T
def SymInv (I : Inv n) := ∀ s i j a b P, I s i j a b P → I (!s) j i b a P
def Zero (G : Graph n) (H : System n) (I : Inv n) :=
  ∃ s a b P, State G H I s 0 0 a b P

theorem lower (cut : LocalCut G H I) {s : Bool} {i j : Nat}
    (h : State G H I s (i+1) j a b P) :
    ∃ w k T, k ≤ i ∧ State G H I s k j w b T := by
  obtain ⟨v,u,e⟩ := origin h.2.1
  obtain ⟨w,k,U,W,l,f,dis,pieces,keep⟩ := cut _ _ _ _ _ _ h v u e
  rcases pieces with ⟨p,q,r⟩|⟨p,q,r⟩
  · obtain ⟨T,t,m,z,jt⟩ := rotate_keep p q dis r
    exact ⟨w,k,T,l,t,f,h.2.2.1,keep T (Or.inl jt) t m z⟩
  · obtain ⟨T,t,m,z,jt⟩ := rotate_keep p q dis r
    exact ⟨w,k,T,l,t,f,h.2.2.1,keep T (Or.inr jt) t m z⟩

theorem descent (cut : LocalCut G H I) (rev : SymInv I)
    {s : Bool} {i j : Nat} {a b : V n} {P : Trace n}
    (h : State G H I s i j a b P) : Zero G H I := by
  cases i with
  | succ i =>
    obtain ⟨w,k,T,le,t⟩ := lower cut h
    exact descent cut rev t
  | zero =>
    cases j with
    | zero => exact ⟨_,_,_,_,h⟩
    | succ j =>
      have r : State G H I (!s) (j+1) 0 b a P :=
        ⟨reversePath h.1,h.2.2.1,by simp only [Bool.not_not]; exact h.2.1,
          rev _ _ _ _ _ _ h.2.2.2⟩
      obtain ⟨w,k,T,le,t⟩ := lower cut r
      exact descent cut rev t
termination_by i+j
decreasing_by all_goals omega

def Start (G : Graph n) (H : System n) (I : Inv n) :=
  ∀ x y i j, First H true i x → First H false j y → Bad H x y →
    (∀ k, k < i+j → ¬ Failure H k) → ∃ P, State G H I true i j x y P

theorem start_min (init : Start G H I) {k : Nat} (fail : Failure H k) :
    ∃ i j a b P, State G H I true i j a b P := by
  by_cases h : ∃ l, l < k ∧ Failure H l
  · obtain ⟨l,lt,f⟩ := h
    exact start_min init f
  have no : ∀ l, l < k → ¬ Failure H l := fun l t u => h ⟨l,t,u⟩
  obtain ⟨a,b,i,j,p,q,bad,rfl⟩ := fail
  have u : First H true i a :=
    ⟨p,fun l t r => no (l+j) (by omega) ⟨a,b,l,j,r,q,bad,rfl⟩⟩
  have v : First H false j b :=
    ⟨q,fun l t r => no (i+l) (by omega) ⟨a,b,i,l,p,r,bad,rfl⟩⟩
  obtain ⟨P,t⟩ := init a b i j u v bad no
  exact ⟨i,j,a,b,P,t⟩
termination_by k

def Finish (G : Graph n) (H : System n) (I : Inv n) (M : Matching n) (C : Trace n) :=
  ∀ s a b P, State G H I s 0 0 a b P →
    ∃ x y Q, Path G.adj x y Q ∧ Apart P.v Q.v ∧ G.adj b x ∧ G.adj y a ∧
      3 ≤ P.size + Q.size ∧ Good M (close (glue P Q b x) a y) ∧
      score C M < score (close (glue P Q b x) a y) M

theorem hopping_of_local (best : Best G M C) (init : Start G H I)
    (cut : LocalCut G H I) (rev : SymInv I) (finish : Finish G H I M C)
    (u : Reached H true a) (v : Reached H false b) : ¬ Bad H a b := by
  intro bad
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := v
  obtain ⟨_,_,_,_,_,h⟩ := start_min init (k := i+j) ⟨a,b,i,j,p,q,bad,rfl⟩
  obtain ⟨s,c,d,P,t⟩ := descent cut rev h
  obtain ⟨x,y,Q,r,sep,e,f,l,good,lt⟩ := finish _ _ _ _ t
  have cyc : Cycle G.adj (close (glue P Q d x) c y) :=
    ⟨_,_,_,t.1.join r e sep,f,l,rfl⟩
  exact Nat.not_lt_of_ge (best.2.2.2 _ cyc good) lt

end Hop
end LW
