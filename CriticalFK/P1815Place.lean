import CriticalFK.P1815Read
import CriticalFK.P1898Callers

/-! P1815, part 8: **the blocks of the spots.** Blocks read the length up to a factor only (`TBlock.norm`, `SBlock.norm`), and the blocks of a shell are those of the prototype
seen through the similarity (`tb`, `sb`). So the seeds of a caller near a shell and of the corresponding caller near the prototype have the same law (`tlaw_moved`, `plaw_moved`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 S15 P557 P701 S11 P1602

section Norm
variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (e₀ : S)

theorem nrm_nrm (π : Measure S) : nrm e₀ (nrm e₀ π) = nrm e₀ π := by
  have h : nrm e₀ (nrm e₀ π) = (nrm e₀ π univ)⁻¹ • nrm e₀ π := ite_eq_left ⟨by rw [measure_univ]; exact one_pos,by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  rw [h, measure_univ, inv_one, one_smul]

theorem nrm_smul (r : ℝ≥0) (hr : 0 < r) (π : Measure S) : nrm e₀ (r • π) = nrm e₀ π := by
  have hr' : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (r • π) univ = (r : ℝ≥0∞) * π univ := by rw [Measure.smul_apply]; rfl
  by_cases h : 0 < π univ ∧ π univ < ⊤
  · have h2 : 0 < (r • π) univ ∧ (r • π) univ < ⊤ := by
      rw [e]; exact ⟨ENNReal.mul_pos hr' h.1.ne',ENNReal.mul_lt_top ENNReal.coe_lt_top h.2⟩
    have e1 : nrm e₀ π = (π univ)⁻¹ • π := ite_eq_left h
    have e2 : nrm e₀ (r • π) = ((r • π) univ)⁻¹ • (r • π) := ite_eq_left h2
    rw [e1, e2, e, ENNReal.mul_inv (.inl hr') (.inl ENNReal.coe_ne_top)]
    ext s hs
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
    rw [mul_comm (r : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc (r : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hr' ENNReal.coe_ne_top, one_mul]
  · have h2 : ¬(0 < (r • π) univ ∧ (r • π) univ < ⊤) := by
      rw [e]; rintro ⟨h3,h4⟩
      refine h ⟨pos_iff_ne_zero.2 fun h5 => ?_,lt_top_iff_ne_top.2 fun h5 => ?_⟩
      · rw [h5, mul_zero] at h3; exact lt_irrefl _ h3
      · rw [h5, ENNReal.mul_top hr'] at h4; exact lt_irrefl _ h4
    have e1 : nrm e₀ π = Measure.dirac e₀ := ite_eq_right h
    have e2 : nrm e₀ (r • π) = Measure.dirac e₀ := ite_eq_right h2
    rw [e1, e2]

theorem lists_nrm (π : Measure S) : lists e₀ (nrm e₀ π) = lists e₀ π := by unfold lists; rw [nrm_nrm]

def TBlock.norm {D : Set S} (T : TBlock e₀ D) : TBlock e₀ D where
  H := T.H.comap (fun r => ((nrm e₀ r.1.1,r.1.2),r.2)) ((((nrm_meas e₀).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  F := fun r => T.F ((nrm e₀ r.1.1,r.1.2),r.2)
  markov := by have := T.markov; infer_instance
  meas := T.meas.comp ((((nrm_meas e₀).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  free := fun π g hg C hC => by
    have h := T.free (nrm e₀ π) g hg C hC
    rw [lists_nrm] at h
    simpa only [Kernel.comap_apply] using h
  read := fun π => by
    have h := T.read (nrm e₀ π)
    rw [lists_nrm] at h
    simpa only [Kernel.comap_apply] using h

def SBlock.norm {D : Set S} (P : SBlock e₀ D) : SBlock e₀ D where
  H := P.H.comap (fun r => (nrm e₀ r.1,r.2)) (((nrm_meas e₀).comp measurable_fst).prodMk measurable_snd)
  F := fun r => P.F (nrm e₀ r.1,r.2)
  markov := by have := P.markov; infer_instance
  meas := P.meas.comp (((nrm_meas e₀).comp measurable_fst).prodMk measurable_snd)
  free := fun π C hC => by
    have h := P.free (nrm e₀ π) C hC
    rw [nrm_nrm] at h
    simpa only [Kernel.comap_apply] using h
  read := fun π => by
    have h := P.read (nrm e₀ π)
    rw [nrm_nrm] at h
    simpa only [Kernel.comap_apply] using h
  flat := fun π x hx y hy => by
    rw [Kernel.comap_apply, Kernel.comap_apply]; exact P.flat _ x hx y hy

theorem prev_measurable {B : ℕ → Set S} (h : ∀ k, MeasurableSet (B k)) (k : ℕ) : MeasurableSet (prev B k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ k => exact h k

end Norm

/-! ### Levels on the sphere -/

abbrev Pl := ST1.Sphere

/-- Level k of the spot a on the sphere. -/
def lev (a : Spot) (k : ℕ) : Set Pl := onSphere (level a k)

theorem lev_open (a : Spot) (k : ℕ) : IsOpen (lev a k) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (level a k).isOpen
theorem lev_meas (a : Spot) (k : ℕ) : MeasurableSet (lev a k) := (lev_open a k).measurableSet
theorem lev_mono (a : Spot) {k l : ℕ} (h : k ≤ l) : lev a k ⊆ lev a l := image_mono (P1898.level_mono a h)

/-- The similarity prototype → shell on the sphere. -/
def sph (c : GridCode) : Pl ≃ᵐ Pl := (P1898.simil c).onePointCongr.toMeasurableEquiv
theorem sph_eq (c : GridCode) : ⇑(sph c) = shellSphere c := rfl
theorem sph_pole (c : GridCode) : (sph c).symm pole = pole := by rw [MeasurableEquiv.symm_apply_eq]; rfl

theorem sph_lev (c : GridCode) (k : ℕ) : (sph c).symm ⁻¹' lev .proto k = lev (.shell c) k := by
  rw [← MeasurableEquiv.image_eq_preimage_symm]
  unfold lev onSphere
  rw [show points (level (.shell c) k) = P1898.simil c '' points (level .proto k) from P1898.level_eq (.shell c) k, image_image, image_image]
  rfl

theorem sph_prev (c : GridCode) (k : ℕ) : (sph c).symm ⁻¹' prev (lev .proto) k = prev (lev (.shell c)) k := by
  cases k with
  | zero => rfl
  | succ k => exact sph_lev c k

theorem mem_shell (c : GridCode) (k : ℕ) (x : Pl) : sph c x ∈ lev (.shell c) k ↔ x ∈ lev .proto k := by
  rw [← sph_lev]; simp

/-! ### Blocks -/

def tb₀ (a : Spot) (k : ℕ) : TBlock (pole : Pl) (prev (lev a) k) := (Classical.choice (tblock_exists pole (prev_measurable (lev_meas a) k))).norm
def sb₀ (a : Spot) (k : ℕ) : SBlock (pole : Pl) (prev (lev a) k) := (Classical.choice (sblock_exists pole (prev_measurable (lev_meas a) k))).norm

def tb : (a : Spot) → (k : ℕ) → TBlock (pole : Pl) (prev (lev a) k)
  | .shell c, k => TBlock.pull pole (sph c).symm (sph_pole c) (prev_measurable (lev_meas _) k) (sph_prev c k) (tb₀ .proto k)
  | .proto, k => tb₀ .proto k
  | .patch U, k => tb₀ (.patch U) k
def sb : (a : Spot) → (k : ℕ) → SBlock (pole : Pl) (prev (lev a) k)
  | .shell c, k => SBlock.pull pole (sph c).symm (sph_pole c) (prev_measurable (lev_meas _) k) (sph_prev c k) (sb₀ .proto k)
  | .proto, k => sb₀ .proto k
  | .patch U, k => sb₀ (.patch U) k

theorem tb_norm (k : ℕ) {π π' : Measure Pl} (h : nrm pole π = nrm pole π') (l₀ l : Lst Pl) : (tb₀ .proto k).H ((π,l₀),l) = (tb₀ .proto k).H ((π',l₀),l) := by
  unfold tb₀ TBlock.norm
  simp only [Kernel.comap_apply, h]
theorem sb_norm (k : ℕ) {π π' : Measure Pl} (h : nrm pole π = nrm pole π') (x : Pl) : (sb₀ .proto k).H (π,x) = (sb₀ .proto k).H (π',x) := by
  unfold sb₀ SBlock.norm
  simp only [Kernel.comap_apply, h]

/-- Lengths which correspond: pulled back and normalized they are equal. -/
def Ratio (c : GridCode) (k : ℕ) (ν ν' : Measure Pl) : Prop := ∃ r : ℝ≥0, 0 < r ∧ (ν'.restrict (lev .proto k)).map (shellSphere c) = r • ν.restrict (lev (.shell c) k)

theorem ratio_nrm {c : GridCode} {k : ℕ} {ν ν' : Measure Pl} (h : Ratio c k ν ν') :
    nrm pole ((ν.restrict (lev (.shell c) k)).map (sph c).symm) = nrm pole (ν'.restrict (lev .proto k)) := by
  obtain ⟨r,hr,e⟩ := h
  have e1 : ν'.restrict (lev .proto k) = r • (ν.restrict (lev (.shell c) k)).map (sph c).symm := by
    rw [← Measure.map_smul, ← e, ← sph_eq, Measure.map_map (sph c).symm.measurable (sph c).measurable]
    have : ⇑(sph c).symm ∘ ⇑(sph c) = id := funext fun x => (sph c).symm_apply_apply x
    rw [this, Measure.map_id]
    exact (sph c).symm.measurable.aemeasurable
  rw [e1, nrm_smul pole r hr]

theorem ratio_zero {c : GridCode} {k : ℕ} {ν ν' : Measure Pl} (h : Ratio c k ν ν') : ν (lev (.shell c) k) = 0 ↔ ν' (lev .proto k) = 0 := by
  obtain ⟨r,hr,e⟩ := h
  have e1 := congrArg (fun μ : Measure Pl => μ univ) e
  rw [← sph_eq, Measure.map_apply (sph c).measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ, ENNReal.smul_def,
    smul_eq_mul] at e1
  rw [e1, mul_eq_zero]
  exact ⟨.inr,fun h => h.resolve_left (by exact_mod_cast hr.ne')⟩

theorem plaw_moved {c : GridCode} {k : ℕ} {ν ν' : Measure Pl} (h : Ratio c k ν ν') {x x' : Pl} (hx : x' ∈ lev .proto k ∨ x ∈ lev (.shell c) k → shellSphere c x' = x) :
    plaw (A := lev) pole sb ν (.shell c) k x = plaw (A := lev) pole sb ν' .proto k x' := by
  have hm : x ∈ lev (.shell c) k ↔ x' ∈ lev .proto k := by
    constructor
    · intro hh; have := hx (.inr hh); rw [← this, ← sph_eq, mem_shell] at hh; exact hh
    · intro hh; have := hx (.inl hh); rw [← this, ← sph_eq, mem_shell]; exact hh
  unfold plaw
  by_cases h1 : x' ∈ lev .proto k
  · rw [ite_eq_left h1, ite_eq_left (hm.2 h1)]
    have e : (sph c).symm x = x' := by rw [MeasurableEquiv.symm_apply_eq]; exact (hx (.inl h1)).symm
    change (sb₀ .proto k).H ((ν.restrict (lev (.shell c) k)).map (sph c).symm,(sph c).symm x) = (sb₀ .proto k).H (ν'.restrict (lev .proto k),x')
    rw [e]; exact sb_norm k (ratio_nrm h) x'
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hm.1 h2)]

theorem tlaw_moved {c : GridCode} {k : ℕ} {ν ν' : Measure Pl} (h : Ratio c k ν ν') {l l' : Lst Pl}
    (hl : sub pole (lev (.shell c) k) l = push (sph c) (sub pole (lev .proto k) l')) (hl' : sub pole (prev (lev (.shell c)) k) l = push (sph c) (sub pole (prev (lev .proto) k) l')) :
    tlaw (A := lev) pole tb ν (.shell c) k l = tlaw (A := lev) pole tb ν' .proto k l' := by
  have hs : ∀ m : Lst Pl, push (sph c).symm (push (sph c) m) = m := fun m => by funext i; unfold push; simp
  unfold tlaw
  change (tb₀ .proto k).H (((ν.restrict (lev (.shell c) k)).map (sph c).symm,push (sph c).symm (sub pole (prev (lev (.shell c)) k) l)),push (sph c).symm (sub pole (lev (.shell c) k) l)) = _
  rw [hl, hl', hs, hs]
  exact tb_norm k (ratio_nrm h) _ _

end CriticalFK.P1815
#print axioms CriticalFK.P1815.tlaw_moved
#print axioms CriticalFK.P1815.plaw_moved
