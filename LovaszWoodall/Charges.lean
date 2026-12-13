import LovaszWoodall.Marks45
namespace LW.Block
open Classical
variable {n : Nat} {S : Scene n} {a x : V n}

abbrev Cell (S : Scene n) := Row S.G S.M S.C

structure Allocation (S : Scene n) (L : List (Cell S)) where
  names : List (V n)
  common : List (V n)
  charge : V n → List (V n)
  size : names.length + common.length = L.length
  small : ((enum S.D).map (fun i => (charge i).length)).sum ≤ 2*names.length
  valid : ∀ i ∈ common, S.C.v i
  named : ∀ a, a ∉ names → charge a = []
  cover : ∀ r ∈ L, ∀ a, S.D a → ∀ x, r.P.v x → S.rim a x → x ∈ charge a ++ common
  single : ∀ r ∈ L, ¬ Big S r → ∃ i ∈ common, r.P.v i
  occurrence : ∀ i ∈ names, ∃ r ∈ L, Double S i r
  times : ∀ i, (charge i).length = 2*(names.filter (· == i)).length
  full : common=[] → ∀ r ∈ L, Big S r

theorem add_two (L : List (V n)) (nd : L.Nodup) (F : V n → List (V n)) (a u v : V n) :
    (L.map (fun i => (if i=a then u::v::F i else F i).length)).sum ≤
      (L.map (fun i => (F i).length)).sum + (if a ∈ L then 2 else 0) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
    have h := ih d
    by_cases m : i=a
    · subst i
      simp only [List.map_cons,List.sum_cons,if_pos rfl,List.length_cons,List.mem_cons,
        true_or,if_true,if_neg ni] at h ⊢
      omega
    simp only [List.map_cons,List.sum_cons,if_neg m,List.mem_cons,Ne.symm m,false_or]; omega

theorem allocate (S : Scene n) (L : List (Cell S)) : Nonempty (Allocation S L) := by
  induction L with
  | nil =>
    refine ⟨⟨[],[],fun _ => [],rfl,?_,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
    generalize enum S.D = J
    induction J with
    | nil => simp
    | cons i J ih => simpa using ih
  | cons r L ih =>
    obtain ⟨T⟩ := ih
    have sz := T.size
    by_cases b : Big S r
    · have big := b
      obtain ⟨a,da,d⟩ := b
      have double := d
      obtain ⟨u,v,_,vu,_,hu,_⟩ := d
      obtain ⟨i,j,_,_,_,_,cover⟩ := two_rims r vu hu
      let F := fun y => if y=a then i::j::T.charge y else T.charge y
      refine ⟨⟨a::T.names,T.common,F,by simp only [List.length_cons]; omega,?_,T.valid,?_,?_,?_,?_,?_,?_⟩⟩
      · have le := add_two _ (nd S.D) T.charge a i j
        rw [if_pos (mem.mpr da)] at le
        have := T.small
        simp only [F,List.length_cons]
        omega
      · intro y ny
        simp only [List.mem_cons,not_or] at ny
        simp [F,ny.1,T.named _ ny.2]
      · intro q m y dy z vz hz
        rcases List.mem_cons.mp m with rfl|m
        · have eq := Double.unique double da dy vz hz
          subst y
          rcases cover z vz hz with h|h <;> simp [F,h]
        have k := T.cover _ m _ dy z vz hz
        by_cases h : y=a
        · subst y
          simp only [F,if_pos rfl,List.cons_append,List.mem_cons]
          exact .inr (.inr k)
        simpa [F,h] using k
      · intro q m n
        exact T.single q ((List.mem_cons.mp m).resolve_left (fun eq => n (eq.symm ▸ big))) n
      · intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,by simp,double⟩
        obtain ⟨q,u,z⟩ := T.occurrence _ m
        exact ⟨_,List.mem_cons_of_mem _ u,z⟩
      · intro y
        by_cases e : y=a
        · subst y; simp [F,T.times]; omega
        simp [F,e,Ne.symm e,T.times]
      intro e q m
      exact (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ big) (T.full e q)
    have single : ∃ z, r.P.v z ∧ ∀ a, S.D a → ∀ i, r.P.v i → S.rim a i → i=z := by
      by_cases h : ∃ a i, S.D a ∧ r.P.v i ∧ S.rim a i
      · obtain ⟨a,i,da,vi,mi⟩ := h
        exact ⟨_,vi,fun _ d _ w m => single_rim b d da w m vi mi⟩
      exact ⟨_,r.p.ends.1,fun _ d _ w m => (h ⟨_,_,d,w,m⟩).elim⟩
    obtain ⟨z,cz,c⟩ := single
    refine ⟨⟨T.names,z::T.common,T.charge,by simp only [List.length_cons]; omega,
      T.small,?_,T.named,?_,?_,?_,T.times,by simp⟩⟩
    · intro i m; exact (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ r.inside _ cz) (T.valid _)
    · intro q m a da i vi mi
      rw [List.mem_append,List.mem_cons]
      rcases List.mem_cons.mp m with rfl|m
      · exact .inr (.inl (c _ da _ vi mi))
      exact (List.mem_append.mp (T.cover q m _ da _ vi mi)).imp_right Or.inr
    · intro q m n
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨z,by simp,cz⟩
      obtain ⟨i,l,h⟩ := T.single q m n
      exact ⟨_,List.mem_cons_of_mem _ l,h⟩
    intro y m
    obtain ⟨q,u,d⟩ := T.occurrence _ m
    exact ⟨_,List.mem_cons_of_mem _ u,d⟩

theorem sum_offset (L : List (V n)) (F : V n → List (V n)) (K : List (V n)) :
    (L.map (fun i => (F i ++ K).length)).sum =
      (L.map (fun i => (F i).length)).sum + L.length*K.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,List.length_append] at *
    omega

namespace Scene
theorem ne (S : Scene n) : S.f.1 ≠ S.f.2 := by
  have e := S.h.mat.1 _ S.mf
  intro h; rw [h] at e; exact S.G.ir _ e

theorem two (S : Scene n) : 2 ≤ (enum S.D).length := by
  have l := length_le (L:=[S.f.1,S.f.2]) (R:=enum S.D) (by simp [S.ne])
    (by simp [S.core.1.left,S.core.1.right])
  exact l

structure Tight (S : Scene n) (L : List (Cell S)) (T : Allocation S L) : Prop where
  size : ∀ a, S.D a → (enum (S.rim a)).length = score S.C S.M + 2 - (enum S.D).length
  clique : ∀ i j, S.D i → S.D j → i ≠ j → S.G.adj i j
  perm : ∀ a, S.D a → (enum (S.rim a)).Perm (T.charge a ++ T.common)
  names : ∀ a, S.D a → a ∈ T.names
  count : (enum S.D).length=2 ∨ T.names.length=(enum S.D).length

theorem tight {L : List (Cell S)} (T : Allocation S L) (len : L.length=score S.C S.M)
    (all : ∀ i, S.C.v i → ∃ r ∈ L, r.P.v i) : Tight S L T := by
  let J := enum S.D
  let F := fun a => (enum (S.rim a)).length
  let K := fun a => (T.charge a ++ T.common).length
  have sz := T.size
  have one := S.one
  have names := S.cover_core T.names T.common (by omega) T.valid (by
    intro a da n i h
    obtain ⟨r,m,v⟩ := all _ (marked h.1)
    have k := T.cover r m a da i v h
    simpa [T.named _ n] using k)
  have rd : J.length ≤ T.names.length := length_le (nd S.D) (fun i m => names i (mem.mp m))
  have inc : ∀ a ∈ J, ∀ i ∈ enum (S.rim a), i ∈ T.charge a ++ T.common := by
    intro a da i m
    obtain ⟨r,k,v⟩ := all _ (marked (mem.mp m).1)
    exact T.cover r k _ (mem.mp da) _ v (mem.mp m)
  obtain ⟨le,eq⟩ := strict_sum (F:=F) (H:=K) J (fun i m => length_le (nd _) (inc i m))
  have up : (J.map K).sum ≤ 2*T.names.length + J.length*(score S.C S.M-T.names.length) := by
    unfold K
    rw [sum_offset,show score S.C S.M-T.names.length=T.common.length by omega]
    exact Nat.add_le_add_right T.small _
  have h := S.two
  obtain ⟨sizes,adj,counts⟩ := clique45 S.G J F _ _ h rd (by omega)
    (fun _ m => bound (mem.mp m)) (Nat.le_trans le up)
  have lo := (uniform J F (score S.C S.M+2-J.length)
    (fun i m => Nat.le_of_eq (sizes i m).symm)).1
  have lim := (block_count h rd (by omega) lo (Nat.le_trans le up)).1
  have equal : (J.map F).sum=(J.map K).sum := by
    rw [lim] at le ⊢
    exact Nat.le_antisymm le (Nat.le_trans up (by
      rcases counts with c|c
      · change J.length = 2 at c
        rw [c]
        omega
      rw [c]
      have l : J.length ≤ score S.C S.M := by omega
      have t : score S.C S.M + 2 - J.length = score S.C S.M - J.length + 2 := by omega
      rw [t,Nat.mul_add,Nat.mul_comm 2,Nat.add_comm]; exact Nat.le_refl _))
  exact ⟨fun i m => sizes _ (mem.mpr m),fun _ _ i j => adj _ (mem.mpr i) _ (mem.mpr j),
    fun i m => perm_of_inclusion (nd _) (inc _ (mem.mpr m)) (Nat.le_of_eq (eq equal _ (mem.mpr m)).symm),
    names,counts⟩
end Scene
end LW.Block
