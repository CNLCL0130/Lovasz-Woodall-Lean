import LovaszWoodall.Adjust
namespace LW.Fan
variable {n : Nat} {G : Graph n} {R L : List (V n)} {x a b : V n}
  {T : V n → V n} {D : Region n} {E : Rel n}

theorem fin_nd (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · simp; intro x _ eq; have := congrArg Fin.val eq; simp at this
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Fin.succ_inj.mp e)) ih

theorem remove_all (A B : List (V n)) (nd : A.Nodup) (sub : ∀ i ∈ A, i ∈ B) :
    ∃ C : List (V n), C.length + A.length ≤ B.length ∧
      (∀ i ∈ C, i ∉ A) ∧ (∀ i ∈ B, i ∉ A → i ∈ C) := by
  induction A generalizing B with
  | nil => exact ⟨B,by simp,by simp,by simp⟩
  | cons i A ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    have m := sub i (by simp)
    obtain ⟨C,l,d,c⟩ := ih (B.erase i) nd' (by
      intro j mj
      exact (List.mem_erase_of_ne (show j ≠ i from fun e => ni (e ▸ mj))).mpr
        (sub _ (List.mem_cons_of_mem _ mj)))
    refine ⟨C.filter (· != i),?_,?_,?_⟩
    · have := List.length_pos_of_mem m
      rw [List.length_erase_of_mem m] at l
      have := List.length_filter_le (· != i) C
      simp only [List.length_cons]; omega
    · intro j mj t
      simp at mj
      rcases List.mem_cons.mp t with eq|u
      · exact mj.2 eq
      exact d _ mj.1 u
    intro j mj t
    simp only [List.mem_cons,not_or] at t
    simp only [List.mem_filter,bne_iff_ne]
    exact And.intro (c _ ((List.mem_erase_of_ne t.1).mpr mj) t.2) t.1

def Valid (E : Rel n) (x : V n) (D : Region n) (T : V n → V n) :=
  (∀ i, D i → E i (T i)) ∧
  ∀ i j, D i → D j → T i = T j → T i ≠ x → i=j

def change (T : V n → V n) (a b : V n) : V n → V n := fun i => if i=a then b else T i

theorem extend (v : Valid E x D T) (e : E a b) (fresh : ∀ i, D i → T i=b → b=x) :
    Valid E x (fun i => i=a ∨ D i) (change T a b) := by
  constructor
  · intro i m
    unfold change; split
    · rename_i eq; exact eq.symm ▸ e
    exact v.1 _ (m.resolve_left (by assumption))
  intro i j mi mj eq ne
  unfold change at eq ne
  by_cases u : i=a <;> by_cases w : j=a
  · exact u.trans w.symm
  · simp only [if_pos u,if_neg w] at eq ne
    exact (ne (fresh _ (mj.resolve_left w) eq.symm)).elim
  · simp only [if_neg u,if_pos w] at eq ne
    exact (ne (eq.trans (fresh _ (mi.resolve_left u) eq))).elim
  simp only [if_neg u,if_neg w] at eq ne
  exact v.2 i j (mi.resolve_left u) (mj.resolve_left w) eq ne

inductive Moves (E : Rel n) (D : Region n) (a : V n) (T : V n → V n) :
    V n → (V n → V n) → Prop
  | init : Moves E D a T a T
  | shift {i j U} : Moves E D a T i U → D j → i ≠ j → E i (U j) →
      Moves E D a T j (change U i (U j))

def vacancy (E : Rel n) (D : Region n) (a : V n) (T : V n → V n) (i : V n) :=
  ∃ U, Moves E D a T i U

theorem moved {i : V n} {U : V n → V n} (p : Moves E D a T i U)
    (init : D a) (v : Valid E x (fun j => D j ∧ j ≠ a) T) :
    D i ∧ Valid E x (fun j => D j ∧ j ≠ i) U ∧
    (∀ j, U j ≠ T j → vacancy E D a T j) ∧
    (∀ j, D j → j ≠ i → ∃ k, D k ∧ k ≠ a ∧ U j=T k) := by
  induction p with
  | init => exact ⟨init,v,fun _ e => (e rfl).elim,fun j m n => ⟨j,m,n,rfl⟩⟩
  | @shift i j U p dj ne e ih =>
    obtain ⟨di,w,prev,im⟩ := ih
    have sub : Valid E x (fun k => (D k ∧ k ≠ i) ∧ k ≠ j) U :=
      ⟨fun _ m => w.1 _ m.1,fun _ _ m l => w.2 _ _ m.1 l.1⟩
    have t := extend sub e (by
      intro k m eq
      exact Classical.byContradiction (fun nx =>
        m.2 (w.2 k j m.1 ⟨dj,ne.symm⟩ eq (fun h => nx (eq.symm.trans h)))))
    have incl : ∀ k, D k ∧ k ≠ j → k=i ∨ (D k ∧ k ≠ i) ∧ k ≠ j := by
      intro k h; by_cases u : k=i
      · exact .inl u
      exact .inr ⟨⟨h.1,u⟩,h.2⟩
    refine ⟨dj,⟨fun k h => t.1 k (incl _ h),fun k l h m => t.2 k l (incl _ h) (incl _ m)⟩,?_,?_⟩
    · intro k h
      by_cases eq : k=i
      · subst k; exact ⟨_,p⟩
      exact prev k (by simpa [change,eq] using h)
    intro k dk _
    unfold change; split
    · exact im _ dj ne.symm
    exact im _ dk (by assumption)

/-- If augmentation fails, the accessible vacancies have fewer
available targets than sources. The distinguished sink has unbounded capacity. -/
theorem deficient (da : D a) (v : Valid E x (fun j => D j ∧ j ≠ a) T)
    (no : ¬ ∃ U, Valid E x D U) :
    ∃ A B : List (V n), A.Nodup ∧ a ∈ A ∧ (∀ i ∈ A, D i) ∧ B.length < A.length ∧
      (∀ i ∈ A, ∀ j, E i j → j ≠ x ∧ j ∈ B) := by
  classical
  let A := (List.finRange n).filter (fun i => decide (vacancy E D a T i))
  have iffA : ∀ i, i ∈ A ↔ vacancy E D a T i := by
    intro i; simp [A,inRange i]
  have ma := (iffA a).mpr ⟨_,.init⟩
  refine ⟨A,(A.erase a).map T,List.Pairwise.filter _ (fin_nd n),ma,?_,?_,?_⟩
  · intro i m
    obtain ⟨U,p⟩ := (iffA i).mp m
    exact (moved p da v).1
  · have := List.length_pos_of_mem ma
    rw [List.length_map,List.length_erase_of_mem ma]; omega
  intro i m j e
  obtain ⟨U,p⟩ := (iffA i).mp m
  obtain ⟨di,w,prev,im⟩ := moved p da v
  have blocked : ¬ (∀ k, D k ∧ k ≠ i → U k=j → j=x) := by
    intro fresh
    have u := extend w e fresh
    have incl : ∀ k, D k → k=i ∨ D k ∧ k ≠ i :=
      fun k dk => (Classical.em (k=i)).imp_right (fun z => ⟨dk,z⟩)
    exact no ⟨_,fun k h => u.1 k (incl _ h),fun k l h t => u.2 k l (incl _ h) (incl _ t)⟩
  refine ⟨fun eq => blocked (fun _ _ _ => eq),?_⟩
  apply Classical.byContradiction
  intro miss
  apply blocked
  rintro k ⟨dk,ne⟩ rfl
  obtain ⟨r,dr,ra,h⟩ := im k dk ne
  have vr : vacancy E D a T r := by
    by_cases eq : U r=T r
    · by_cases ri : r=i
      · subst r; exact ⟨_,p⟩
      exact ⟨_,.shift p dr (Ne.symm ri) (by rw [eq,← h]; exact e)⟩
    exact prev _ eq
  exact (miss (List.mem_map.mpr ⟨r,(List.mem_erase_of_ne ra).mpr ((iffA _).mpr vr),h.symm⟩)).elim

def Next (G : Graph n) (R : List (V n)) : Rel n :=
  fun i j => j ∉ R ∧ (i=j ∨ G.adj i j)

theorem route (h : KConnected G R.length) (out : x ∉ R)
    (l : List (V n)) (nd : l.Nodup) (nx : x ∉ l) :
    ∃ T, Valid (Next G R) x (fun i => i ∈ l) T := by
  induction l with
  | nil => exact ⟨id,fun _ m => (List.not_mem_nil m).elim,fun _ _ m => (List.not_mem_nil m).elim⟩
  | cons a l ih =>
    obtain ⟨na,d⟩ := List.nodup_cons.mp nd
    obtain ⟨T,v⟩ := ih d (fun m => nx (List.mem_cons_of_mem _ m))
    apply Classical.byContradiction
    intro no
    have inc : ∀ i, i ∈ a::l ∧ i ≠ a → i ∈ l :=
      fun _ t => (List.mem_cons.mp t.1).resolve_left t.2
    obtain ⟨A,B,dA,ma,sub,lt,closed⟩ := deficient (T:=T) (a:=a) (by simp)
      ⟨fun _ m => v.1 _ (inc _ m),fun _ _ m j => v.2 _ _ (inc _ m) (inc _ j)⟩ no
    obtain ⟨C,len,dis,keep⟩ := remove_all A (B++R) dA (by
      intro i mi
      apply List.mem_append.mpr
      by_cases r : i ∈ R
      · exact .inr r
      exact .inl (closed i mi i ⟨r,.inl rfl⟩).2)
    have small : C.length < R.length := by rw [List.length_append] at len; omega
    have ax : x ∉ A := fun m => nx (sub x m)
    let S := C.filter (· != x)
    have sm := Nat.lt_of_le_of_lt (List.length_filter_le (· != x) C) small
    obtain ⟨P,p,off⟩ := h.2 S sm a x (by
      intro m; exact dis _ (List.mem_filter.mp m).1 ma) (by simp [S])
    have stay : ∀ {i j Q}, Path G.adj i j Q → (∀ z, Q.v z → z ∉ S) → i ∈ A → j ∈ A := by
      intro i j Q t
      induction t with
      | one => exact fun _ u => u
      | @join i b c j U W p q e _ left right =>
        intro avoid m
        have u := left (fun _ k => avoid _ (.inl k)) m
        apply right (fun _ k => avoid _ (.inr k))
        by_cases r : c ∈ R
        · apply Classical.byContradiction
          intro t
          exact avoid c (.inr q.ends.1) (List.mem_filter.mpr
            ⟨keep c (List.mem_append.mpr (.inr r)) t,by simp; intro eq; exact out (eq ▸ r)⟩)
        obtain ⟨cx,w⟩ := closed b u c ⟨r,.inr e⟩
        apply Classical.byContradiction
        intro t
        exact avoid c (.inr q.ends.1) (List.mem_filter.mpr
          ⟨keep c (List.mem_append.mpr (.inl w)) t,by simp [cx]⟩)
    exact ax (stay p off ma)

theorem fan_map (h : KConnected G R.length) (out : x ∉ R) :
    ∃ T, Valid (Next G R) x (fun i => i ≠ x) T := by
  obtain ⟨T,v⟩ := route h out ((List.finRange n).erase x) ((fin_nd n).erase _)
    (fin_nd n).not_mem_erase
  have sub : ∀ i : V n, i ≠ x → i ∈ (List.finRange n).erase x :=
    fun i d => (List.mem_erase_of_ne d).mpr (inRange _)
  exact ⟨T,fun i d => v.1 i (sub _ d),fun i j u w => v.2 i j (sub _ u) (sub _ w)⟩
end LW.Fan
