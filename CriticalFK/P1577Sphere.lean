import CriticalFK.P801Reader
import CriticalFK.P170NestedLaw

/-! The law of the loops on the sphere, step `S02.CLE4SphereLaw`: existence, uniqueness and the simple loops are `S43.WholePlane`,
the invariance is `S43.WholePlaneMobius`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CriticalFK.P1577

theorem spec (h1 : S43.WholePlane) : ST3.IsWholePlaneNestedCLE4 ST3.cle4Law :=
  Classical.epsilon_spec (p := ST3.IsWholePlaneNestedCLE4) h1.1.exists

theorem invariant (h1 : S43.WholePlane) (h2 : S43.WholePlaneMobius) (f : ST2.Sphere ≃ₜ ST2.Sphere) (hf : ST2.IsMobius f) :
    (ST3.cle4Law : Measure ST3.LoopCollection).map (ST3.mapCollection f) = (ST3.cle4Law : Measure ST3.LoopCollection) := by
  obtain ⟨a,b,c,d,hd,hp⟩ := hf
  have h := h2 ST3.cle4Law (spec h1) a b c d hd f (fun w hw => by
    rw [hp]
    show ST2.fractional a b c d (OnePoint.some w) = _
    simp only [ST2.fractional, OnePoint.elim_some, hw, if_false]
    rfl)
  have h' := congrArg (fun ν : ProbabilityMeasure ST3.LoopCollection => (ν : Measure ST3.LoopCollection)) h
  simpa using h'

theorem CLE4SphereLaw_of (h1 : CriticalFK.S43.WholePlane) (h2 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.S02.CLE4SphereLaw := by
  obtain ⟨hu, hp⟩ := h1
  have hs := spec ⟨hu,hp⟩
  obtain ⟨-, h3, h4⟩ := hp _ hs
  refine ⟨hs, fun ν hν => hu.unique hν hs, fun f hf => invariant ⟨hu,hp⟩ h2 f hf, h3, ?_⟩
  refine measure_mono_null (t := {Γ | ¬ Nonempty (ST3.Occurrence Γ)}) ?_ h4
  rintro Γ hΓ ⟨⟨p,hq⟩⟩
  rw [Set.mem_singleton_iff] at hΓ
  subst hΓ
  exact Nat.not_lt_zero _ hq

#print axioms CLE4SphereLaw_of
end CriticalFK.P1577
