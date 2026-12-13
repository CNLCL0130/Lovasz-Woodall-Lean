import LovaszWoodall.Common46
namespace LW.Block.Scene
open HopOne Classical
variable {n : Nat} {S : Scene n} {x y a b i j : V n}

def Mark (S : Scene n) (i : V n) := ∃ a, S.D a ∧ S.rim a i
def Reserve (S : Scene n) (x y i : V n) :=
  S.Mark i ∧ ¬ OnSegment S.G S.M S.C y i ∧
    ∀ z, z=x ∨ z=y → Access46 S.G S.D S.f i z

theorem private_mark (da : S.D a) :
    ∃ i, S.rim a i ∧ ∀ b, S.D b → S.G.adj b i → b=a := by
  obtain ⟨L,T,t⟩ := select_tight S
  obtain ⟨r,_,i,j,ne,vi,vj,m,k⟩ := T.occurrence a (t.names _ da)
  refine ⟨i,m,?_⟩
  intro b db e
  apply Classical.byContradiction
  intro h
  exact ne (separate db da h _ _ (init ⟨marked m.1,.inl e⟩) k.1 (r.seg S.o.1 vi vj))

theorem access_of (da : S.D a) (db : S.D b) (ne : a ≠ b)
    (m : S.rim a i) (e : S.G.adj b x) : Access46 S.G S.D S.f i x := by
  obtain ⟨P,p,h,k⟩ := S.core.1.join _ _ da db ne
  exact ⟨_,_,_,p,h,k,S.G.sym (adjacent_mark da m.1),e⟩

theorem reserve_of (cx : S.Common x) (da : S.D a) (m : S.rim a i)
    (db : S.D b) (ne : a ≠ b) (e : S.G.adj b y) (cy : S.C.v y) (d : i ≠ y) :
    S.Reserve x y i := by
  refine ⟨⟨_,da,m⟩,fun s => d (separate da db ne _ _ m.1 (init ⟨cy,.inl e⟩)
    (seg_sym S.o.1 s)),?_⟩
  rintro z (rfl|rfl)
  · exact access_of da db ne m (cx.2 _ db)
  exact access_of da db ne m e

theorem add_private {A : Region n} (K L : List (V n)) (dk : K.Nodup) (dl : L.Nodup)
    (sub : ∀ i ∈ K, A i) (good : ∀ a ∈ L, S.D a ∧
      ∀ i, S.rim a i → (∀ b, S.D b → S.G.adj b i → b=a) → A i)
    (dis : ∀ i ∈ K, ∀ a ∈ L, S.rim a i → (∀ b, S.D b → S.G.adj b i → b=a) → False) :
    K.length + L.length ≤ (enum A).length := by
  induction L generalizing K with
  | nil => simpa using length_le dk (R:=enum A) (fun i m => mem.mpr (sub _ m))
  | cons a L ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp dl
    obtain ⟨da,h⟩ := good _ (List.mem_cons_self ..)
    obtain ⟨i,r,z⟩ := private_mark da
    have ni : i ∉ K := fun m => dis _ m _ (List.mem_cons_self ..) r z
    have aux := ih (i::K) (List.nodup_cons.mpr ⟨ni,dk⟩) nd (by
      intro j m
      rcases List.mem_cons.mp m with rfl|k
      · exact h _ r z
      exact sub _ k) (fun _ m => good _ (List.mem_cons_of_mem _ m)) (by
        intro j m b v u p
        rcases List.mem_cons.mp m with rfl|k
        · exact na ((p _ da (adjacent_mark da r.1)).symm ▸ v)
        exact dis _ k _ (List.mem_cons_of_mem _ v) u p)
    simp only [List.length_cons] at aux ⊢
    omega

theorem reserve_lower (cx : S.Common x) (cy : S.C.v y) (db : S.D b) (e : S.G.adj b y) :
    score S.C S.M ≤ (enum (S.Reserve x y)).length := by
  obtain ⟨a,da,ne⟩ := S.other b
  obtain ⟨L,T,t⟩ := select_tight S
  let J := (enum S.D).erase a
  let K := enum (S.rim a)
  have len : J.length = (enum S.D).length-1 := List.length_erase_of_mem (mem.mpr da)
  have j : ∀ c ∈ J, S.D c ∧ c ≠ a := by
    intro c m
    exact ⟨mem.mp (List.mem_of_mem_erase m),fun h => (nd S.D).not_mem_erase (h ▸ m)⟩
  have z : b ∈ J := (List.mem_erase_of_ne ne.symm).mpr (mem.mpr db)
  have size : K.length = score S.C S.M + 2 - (enum S.D).length := t.size _ da
  have := S.two
  by_cases hy : y ∈ K
  · have ay := adjacent_mark da (mem.mp hy).1
    have h : (K.erase y).length + J.length ≤ (enum (S.Reserve x y)).length := by
      apply add_private (S:=S) _ _ ((nd _).erase _) ((nd _).erase _)
      · intro i m
        exact reserve_of cx da (mem.mp (List.mem_of_mem_erase m)) db ne e cy
          (fun eq => (nd _).not_mem_erase (eq ▸ m))
      · intro c m
        obtain ⟨dc,n⟩ := j _ m
        exact ⟨dc,fun i r p => reserve_of cx dc r da n ay cy
          (fun eq => n (p _ da (eq.symm ▸ ay)).symm)⟩
      intro i m c l _ p
      exact (j _ l).2 (p _ da (adjacent_mark da (mem.mp (List.mem_of_mem_erase m)).1)).symm
    rw [List.length_erase_of_mem hy] at h
    omega
  have h : K.length + (J.erase b).length ≤ (enum (S.Reserve x y)).length := by
    apply add_private (S:=S) _ _ (nd _) (((nd _).erase _).erase _)
    · intro i m
      exact reserve_of cx da (mem.mp m) db ne e cy (fun eq => hy (eq ▸ m))
    · intro c m
      have dc := (j _ (List.mem_of_mem_erase m)).1
      have n : c ≠ b := fun eq => ((nd S.D).erase a).not_mem_erase (eq ▸ m)
      exact ⟨dc,fun i r p => reserve_of cx dc r db n e cy
        (fun eq => n (p _ db (eq.symm ▸ e)).symm)⟩
    intro i m c l _ p
    exact (j _ (List.mem_of_mem_erase l)).2 (p _ da (adjacent_mark da (mem.mp m).1)).symm
  rw [List.length_erase_of_mem z] at h
  omega
end LW.Block.Scene
