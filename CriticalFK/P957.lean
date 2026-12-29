import CriticalFK.P957Match

/-! P957: the explicit seed tapes match the detached children (`P842.Gap3`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P957
open I01 S48 P656 P659 P657 P842

/-- A detached child is a birth, or it keeps the list of its parent. -/
theorem detached_shape {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) :
    (∃ pos, detachedCaller x c e = freshCaller x e.child pos) ∨
    (c.eligible.filter (· ∈ e.child.boundary) ≠ [] ∧
      detachedCaller x c e = ⟨e.child,c.poolKey,c.originalRim,
        c.eligible.filter (· ∈ e.child.boundary),0,false,false⟩) := by
  unfold detachedCaller
  cases e.step with
  | face s runs => exact .inl ⟨true,rfl⟩
  | bridge s j =>
    dsimp only
    split_ifs with h
    · exact .inl ⟨false,rfl⟩
    · exact .inr ⟨h,rfl⟩

theorem start_sub {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) :
    ∀ t ∈ (startCaller J u w).eligible, t ∈ (startCaller J u w).originalRim := by
  cases w with
  | none => exact fun t ht => List.mem_rotate.mpr ht
  | some w => exact fun t ht => List.mem_of_mem_take (List.mem_of_mem_drop ht)

section tapes
variable {w : Window} {x : FanInput} {i : ℕ} {J : JoinedDisk x.1.1 x.1.2}
  {ev : PeelEvent (ST1.representative J.sample.1)} {A : SideData ev.child}

theorem fillings_eq (hJ : joinedDisk x.1.2 = some J)
    (hev : (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev) :
    fillings w x i = ev.child.filling := by
  unfold fillings
  simp only [hJ,hev,Option.map_some,Option.getD_some]

theorem raw_eq (hJ : joinedDisk x.1.2 = some J)
    (hev : (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev)
    (hp : 0 < ev.child.filling.1) (hA : sideOption ev.child = some A) (a : Tapes)
    {q v : SeedKey} (h : localKeys A.loopsMap A.births q = some v) :
    rawTapes w (x,a) i q = x.2 v := by
  unfold rawTapes copiedKey
  simp only [hJ,hev,ite_eq_left hp,hA,Option.bind_some,h]

theorem child_eq (hJ : joinedDisk x.1.2 = some J)
    (hev : (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev)
    (hA : sideOption ev.child = some A) (u : Tapes) (q : SeedKey) :
    childTapes w x u i q =
      if 0 < ev.child.filling.1 ∧
          (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = false ∧
          q.1 = 2 ∧ q.2.1 = A.cap.interior.key then
        splice ev.child.filling.1
          ((detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).eligible.map fun t =>
            A.cap.interior.boundary.idxOf (A.names.symm t)).toFinset
          (fun m => A.cap.interior.boundary.idxOf (A.names.symm
            ((entry (seeded J x.2)
              (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) m).getD 0)))
          (targetSeed (u i) A.cap.interior.key) q.2.2
      else u i q := by
  unfold childTapes
  simp only [hJ,hev,hA]

theorem copies (hJ : joinedDisk x.1.2 = some J)
    (hev : (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev)
    (hp : 0 < ev.child.filling.1) (hA : sideOption ev.child = some A) (a : Tapes) :
    Copies (x := seeded J x.2) A (childTapes w x (rawTapes w (x,a)) i) := by
  constructor
  · intro j v h
    rw [child_eq hJ hev hA,ite_eq_right (by simp)]
    exact raw_eq hJ hev hp hA a h
  · intro b v h
    unfold sourceSeed
    rw [child_eq hJ hev hA,ite_eq_right (by simp)]
    exact raw_eq hJ hev hp hA a (by simp [localKeys,h])
  · intro b v hb h j
    unfold targetSeed
    rw [child_eq hJ hev hA,ite_eq_right (fun hh => hb hh.2.2.2)]
    exact raw_eq hJ hev hp hA a (by simp [localKeys,h])

end tapes

theorem Gap3_of : CriticalFK.P842.Gap3 := by
  intro hcap win hw x w a hk hv hg hraw hdense
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec x.1.2 (P481.CapSphere_of x.1 (by omega)).1
  refine ⟨J,hJ,?_⟩
  intro i ev hev hp
  change (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev at hev
  obtain ⟨A₀,hA₀,-,-⟩ := hcap x.1 hk x.2 w hv J hJ
  obtain ⟨A,hA⟩ := sideOption_exists (A₀ ⟨(i,ev),hev,hp⟩) (hA₀ ⟨(i,ev),hev,hp⟩)
  have hout : (output w (x,a)).2 i =
      (ev.child.filling,childTapes w x (rawTapes w (x,a)) i) :=
    Prod.ext (fillings_eq hJ hev) rfl
  rw [hout]
  refine ⟨A.cap,sideOption_spec hA,A.names,?_⟩
  have hcop := copies hJ hev hp hA a
  have hval : CallerValid (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev) :=
    detached_valid (List.mem_of_getElem? hev)
  have hwin := hw x.1 hk x.2 w hv J hJ i ev hev hp
  change SeedMatch (seeded J x.2) (seeded A.cap (childTapes w x (rawTapes w (x,a)) i))
    (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev)
    (startCaller A.cap (childTapes w x (rawTapes w (x,a)) i)
      (win w ((rootRecord w (x.1,x.2)).1,(rootRecord w (x.1,x.2)).2.1) i)) A.names
  have hchild := child_eq hJ hev hA (rawTapes w (x,a))
  rcases detached_shape (seeded J x.2) (startCaller J x.2 w) ev with ⟨pos,hs⟩ | ⟨hne,hs⟩
  · rw [hwin.1.mp (by rw [hs]; rfl),hs]
    refine match_fresh hcop hp hg.1 (hdense i) ?_ pos true
    intro j
    unfold targetSeed
    rw [hchild,ite_eq_right (by rw [hs]; simp [freshCaller])]
    exact raw_eq hJ hev hp hA a (by simp [localKeys,root_key A hp])
  · have hf : (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = false := by
      rw [hs]
    obtain ⟨lo,hi,hvw,-,-,h0,hel⟩ := hwin.2 hf
    rw [hvw]
    refine match_inherited hcop hp hg.1 (hdense i) hval (by rw [hs]) hf h0 (by rw [hs]; exact hne)
      ?_ hel ((hraw i).1 A.cap.interior.key ev.child.filling.1) ?_
    · rw [hs]
      exact fun t ht => start_sub J x.2 w t (List.mem_filter.mp ht).1
    · intro j
      exact (hchild (2,A.cap.interior.key,j)).trans (ite_eq_left ⟨hp,hf,rfl,rfl⟩)

end CriticalFK.P957

#print axioms CriticalFK.P957.Gap3_of
