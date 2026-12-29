import CriticalFK.P621Plan
import CriticalFK.P760
import CriticalFK.P761Lift
import CriticalFK.P762
import CriticalFK.P763

/-! K22: `S49.E5_pair` from the one identity which its proof uses, instead of the whole text of `S08.P5_9e` (which was dropped from the list of steps; its second
clause is the old route with limits below 2). -/
namespace CriticalFK.K22

/-- **Not proved anywhere yet.** The separated pair of critical disks is made of two independent disks of perimeter one, scaled to total area one: the case γ = 2,
C = `criticalPalmConstant` of the first clause of `S08.P5_9e`.
Idea: scaling of `S04.diskLaw 2`, disintegration over the two areas (`S08.U5_9_measurable`), and `dA₁ dA₂ = 2 s⁻⁵ ds dv` for `A₁ = v/s²`, `A₂ = (1-v)/s²`. -/
def PairScaling : Prop :=
  S08.homogeneousPairLaw 2 S08.criticalPalmConstant = S08.separatedQuantumPairLaw 2 S08.criticalPalmConstant

theorem pairScaling_of (h : S08.P5_9e) : PairScaling :=
  h.1 2 S08.criticalPalmConstant (Or.inr rfl) (by unfold S08.criticalPalmConstant; positivity)

/-- The proof of `P621.E5_pair_plan` with the identity in the place of `S08.P5_9e`. -/
theorem E5_pair_of (hd : S49.E5_disk) (ha : S49.E3_area) (hm : S49.E1_marks) (hn : S43.NestedDisk)
    (hs : PairScaling) : S49.E5_pair := by
  intro J hJ hpair
  obtain ⟨K, hK⟩ := P760.Gap3_of hd hm hn
  obtain ⟨L, hL⟩ := P761.Gap4_of ha K hK J hJ hpair
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := P762.Gap5_of J L hL
  refine ⟨Q, hQ1, ?_, hQ3⟩
  rw [hQ2, P763.Gap6_of]
  exact congrArg (fun m => S08.decoratedPairLaw m S49.nest) hs

end CriticalFK.K22
