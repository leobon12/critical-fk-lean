import CriticalFK.P503Isom

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open ST1 S03 I01 Equiv

theorem reroot_raw {p : ℕ} (D E : PositiveDisk p) (i : ℕ) :
    IsReroot (.inr D) (.inr E) i ↔
      Nonempty (((P182.rawD D).reroot i).Iso (P182.rawD E)) := by
  have hp : p ≠ 0 := Nat.ne_of_gt D.2.property.1
  simp only [IsReroot,hp,↓reduceIte]
  constructor
  · rintro ⟨r,hr,h⟩
    have hr' : (faceRotation (representative D.2.val).1.val)^[i] (root D.1) = r :=
      Option.some.inj hr
    subst r
    obtain ⟨e,hf,hg,hP,hr⟩ := (isom_positive E _ _ _ _).mp h
    exact ⟨(show (P182.rawD E).Iso ((P182.rawD D).reroot i) from
      ⟨e,hg,hf,hP,hr⟩).symm⟩
  · rintro ⟨e⟩
    refine ⟨_,rfl,(isom_positive E _ _ _ _).mpr ?_⟩
    exact ⟨e.symm.ψ,e.symm.e,e.symm.f,e.symm.A,e.symm.r⟩

theorem reroot_source_unique {p i : ℕ} {D E F : Disk p}
    (hD : IsReroot D F i) (hE : IsReroot E F i) : D = E := by
  by_cases hp : p = 0
  · simp only [IsReroot,hp,↓reduceIte] at hD hE
    exact hD.trans hE.symm
  cases D with
  | inl D => exact (hp D.property).elim
  | inr D =>
    cases E with
    | inl E => exact (hp E.property).elim
    | inr E =>
      cases F with
      | inl F => exact (hp F.property).elim
      | inr F =>
        obtain ⟨d⟩ := (reroot_raw D F i).mp hD
        obtain ⟨e⟩ := (reroot_raw E F i).mp hE
        exact congrArg Sum.inr (P182.rawD_injective ((d.trans e.symm).ofReroot i))

theorem reroot_preimage {p : ℕ} (E : Disk p) (i : ℕ) (hi : i ≤ p) :
    ∃ D, IsReroot D E i := by
  by_cases hp : p = 0
  · exact ⟨E,by simp [IsReroot,hp]⟩
  cases E with
  | inl E => exact (hp E.property).elim
  | inr E =>
    obtain ⟨D,⟨e⟩⟩ := P182.rawD_surjective ((P182.rawD E).reroot (p-i))
      ((P182.rawD E).reroot_isDisk (P182.rawD_isDisk E) (p-i))
    refine ⟨.inr D,(reroot_raw D E i).mpr ⟨?_⟩⟩
    have h := (e.reroot i).symm
    rw [(P182.rawD E).reroot_full (P182.rawD_isDisk E) hi] at h
    exact h

theorem reroot_stats {p i : ℕ} {D E : Disk p} (h : IsReroot D E i) :
    diskVolume D = diskVolume E ∧ diskLoops D = diskLoops E ∧
      P73.diskEdges D = P73.diskEdges E := by
  by_cases hp : p = 0
  · simp only [IsReroot,hp,↓reduceIte] at h
    subst E; exact ⟨rfl,rfl,rfl⟩
  cases D with
  | inl D => exact (hp D.property).elim
  | inr D =>
    cases E with
    | inl E => exact (hp E.property).elim
    | inr E =>
      obtain ⟨e⟩ := (reroot_raw D E i).mp h
      have hv : diskVolume (.inr D) = diskVolume (.inr E) := by
        rw [← P182.rawD_vol,← P182.rawD_vol]
        simpa only [P182.Raw.vol,P182.Raw.reroot] using e.vol_eq
      have hl : diskLoops (.inr D) = diskLoops (.inr E) := by
        rw [← P182.rawD_loops,← P182.rawD_loops]
        have he := e.loops_eq
        unfold P182.Raw.loops P182.Raw.loopRel P182.Raw.reroot at he
        exact he
      refine ⟨hv,hl,?_⟩
      have hd := P73.disk_volume_perimeter (.inr D)
      have he := P73.disk_volume_perimeter (.inr E)
      omega

end CriticalFK.P503
