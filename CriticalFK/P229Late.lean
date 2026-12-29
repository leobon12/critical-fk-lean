import CriticalFK.P230Path
import CriticalFK.P110Dom

/-! P229: positive cuts at arbitrarily late raw times are a property of the branch alone, the
same for all pairs of marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05
open S04 (DiskAut autMap)

variable {d d' : MarkedD} {g : Geometry}

/-- A positive cut after `s`, at any point of the disk. -/
def LateQ (d : MarkedD) (g : Geometry) : Prop := ∀ s : ℝ≥0, ∃ q, P100.Cuts d g q ∧
  isPositiveBirth g (birthTime d g q).toNNReal ∧ s < (birthTime d g q).toNNReal

theorem late_iff (hd : P112.Marks d) (hg : P100.Fair g) : P230.Late d g ↔ LateQ d g := by
  refine forall_congr' fun s => ⟨?_, ?_⟩
  · rintro ⟨n, ⟨c, hc, hp⟩, hs⟩
    obtain ⟨h1, -, rfl⟩ := P100.raw_iff.1 hc
    exact ⟨_, h1, by simpa [P100.recd] using hp, hs⟩
  · rintro ⟨q, h1, h2, h3⟩
    have hp := h1.probe hd hg
    refine ⟨_, ⟨_, h1.raw hd hg 2, ?_⟩, ?_⟩
    · have : isPositiveBirth g (birthTime d g (rationalPoint
          (firstProbe (bornRegion d g q)))).toNNReal := by rw [h1.birth_eq hd hg hp]; exact h2
      simpa [P100.recd] using this
    · unfold P230.rawT
      rw [h1.birth_eq hd hg hp]; exact h3

theorem lateQ_marks (h1 : d'.1.2 = d.1.2) (h2 : d'.2 = d.2) (h : LateQ d g) : LateQ d' g := by
  obtain ⟨⟨D, x⟩, y⟩ := d; obtain ⟨⟨D', x'⟩, y'⟩ := d'
  dsimp only at h1 h2
  subst h1; subst h2; exact h

theorem lateQ_cov {A : DiskAut} (k : P100.Cov 2 A 1 d d') (hg : P100.Fair g) :
    LateQ d g ↔ LateQ d' g := by
  have s := P110.scaled_one g
  refine forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨q, h1, h2, h3⟩
    set p := autMap (P88.autI A) q
    have hp : p ∈ IGBlueprint.D := P100.aut_ball _ h1.1
    have e : autMap A p = q := P100.aut_right A (P100.mem_D.1 h1.1).le
    have eb := k.birth s hg hp
    rw [e, ENNReal.coe_one, one_mul] at eb
    exact ⟨p, (k.cuts s hg hp).1 (e.symm ▸ h1), eb ▸ h2, eb ▸ h3⟩
  · rintro ⟨p, h1, h2, h3⟩
    have eb := k.birth s hg h1.1
    rw [ENNReal.coe_one, one_mul] at eb
    exact ⟨autMap A p, (k.cuts s hg h1.1).2 h1, eb.symm ▸ h2, eb.symm ▸ h3⟩

/-- **All marks at once.** -/
theorem late_all (hd : P112.Marks d) (hg : P100.Fair g) (h : P230.Late d g)
    (hd' : P112.Marks d') : P230.Late d' g := by
  obtain ⟨A, x, k⟩ := P110.cov_std 2 hd
  obtain ⟨A', x', k'⟩ := P110.cov_std 2 hd'
  refine (late_iff hd' hg).2 ((lateQ_cov k' hg).2 (lateQ_marks (d := fieldParent x) rfl rfl
    ((lateQ_cov k hg).1 ((late_iff hd hg).1 h))))

/-- Almost every branch has late positive cuts for all marks. -/
theorem ae_late (h1 : S07.P5_3) (h2 : S04.L4_4_limit) (h3 : S44.CritMap_exists) :
    ∀ᵐ g ∂S44.critLaw, P100.Fair g ∧ ∀ d, P112.Marks d → P230.Late d g := by
  have hz : ((1, 1) : ℝ × ℝ) ∈ F04.positiveQuadrant := ⟨one_pos, one_pos⟩
  have h := P230.ae_read h1 h2 h3 hz
  have := P230.branchLaw_sfinite
  have : IsProbabilityMeasure (J 2 (1, 1)) := P101.J_prob h2 (Or.inr rfl) (show (0 : ℝ) < 1 + 1 by norm_num) _
  unfold S07.cutLaw at h
  obtain ⟨d, hd⟩ := (Measure.ae_ae_of_ae_prod h).exists
  filter_upwards [hd] with g hg
  exact ⟨hg.2.1, fun d' hd' => late_all hg.1 hg.2.1 hg.2.2.late hd'⟩

end CriticalFK.P229
