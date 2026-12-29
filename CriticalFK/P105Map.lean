import CriticalFK.P105Branch
import CriticalFK.P106Target
import CriticalFK.P104Rep
import CriticalFK.P88Class
import CriticalFK.P88Mark
import QuantumZipper.Proofs.Loewner.Algebra
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.Zipper.B3dDet

/-! P105: the domains of the run of a branch in a new scale. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open P106 (Gen drv dom)
open S04 (DiskAut autMap cayley uncayley)

/-- The dilation of the half-plane as an automorphism of the disk. -/
def sg (a : ℝ) (ha : 0 < a) : DiskAut := ⟨(((1 - a) / (1 + a) : ℝ), 1), by
  refine ⟨?_, norm_one⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + a), div_lt_one (by linarith), abs_lt]
  constructor <;> linarith⟩

theorem cayley_le {w : ℂ} (h : 0 ≤ w.im) : ‖cayley w‖ ≤ 1 := by
  unfold cayley
  rw [norm_div, div_le_one (norm_pos_iff.2 (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg h))]
  have h1 : Complex.normSq (w - Complex.I) ≤ Complex.normSq (w + Complex.I) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem sg_cayley {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 ≤ w.im) : autMap (sg a ha) (cayley w) = cayley (a * w) := by
  have h1 : w + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw
  have h2 : (a : ℂ) * w + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simpa using mul_nonneg ha.le hw)
  have h2' : w * (a : ℂ) + Complex.I ≠ 0 := by rwa [mul_comm]
  have h3 : (1 : ℂ) + a ≠ 0 := by
    have : ((1 + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have h4 : (1 : ℂ) - ((1 - a) / (1 + a) : ℝ) * cayley w ≠ 0 := by
    have := P88.one_sub_ne (sg a ha).2.1 (z := cayley w) (cayley_le hw)
    simpa [sg] using this
  rw [P88.autMap_def]
  simp only [sg, one_mul, Complex.conj_ofReal]
  rw [div_eq_iff h4]
  unfold cayley
  push_cast
  field_simp
  ring


theorem mem_ball_im {q : ℂ} (hq : q ∈ IGBlueprint.D) : ∃ w ∈ H, cayley w = q := P106.cayley_bij.surjOn hq

/-! ### Components -/

/-- A map which is continuous with its inverse carries components to components. -/
theorem image_comp {f k : ℂ → ℂ} {A : Set ℂ} (hf : ContinuousOn f A) (hk : ContinuousOn k (f '' A)) (hkf : ∀ x ∈ A, k (f x) = x)
    {x : ℂ} (hx : x ∈ A) : f '' connectedComponentIn A x = connectedComponentIn (f '' A) (f x) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · exact (isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (image_mono (connectedComponentIn_subset _ _))
  · have hs := connectedComponentIn_subset (f '' A) (f x)
    have h1 : k '' connectedComponentIn (f '' A) (f x) ⊆ connectedComponentIn A x := by
      refine (isPreconnected_connectedComponentIn.image k (hk.mono hs)).subset_connectedComponentIn
        ⟨f x, mem_connectedComponentIn (mem_image_of_mem f hx), hkf x hx⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hs hz
      rwa [hkf a ha]
    obtain ⟨a, ha, rfl⟩ := hs hy
    exact ⟨a, by rw [← hkf a ha]; exact h1 (mem_image_of_mem k hy), rfl⟩

theorem aut_image_comp (g : DiskAut) {A : Set ℂ} (hA : A ⊆ IGBlueprint.D) (x : ℂ) (hx : x ∈ IGBlueprint.D) :
    autMap g '' connectedComponentIn A x = connectedComponentIn (autMap g '' A) (autMap g x) := by
  have hc : ∀ z ∈ IGBlueprint.D, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.1 hz).le
  by_cases h : x ∈ A
  · refine image_comp (k := autMap (P88.autI g)) ?_ ?_ (fun z hz => P88.autI_autMap g (hc z (hA hz))) h
    · exact (P88.autMap_cont g).mono fun z hz => mem_closedBall_zero_iff.2 (hc z (hA hz))
    · refine (P88.autMap_cont _).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 (P88.autMap_le g (hc z (hA hz)))
  · rw [connectedComponentIn_eq_empty h, image_empty, connectedComponentIn_eq_empty]
    rintro ⟨z, hz, e⟩
    exact h (P88.aut_inj g (hc z (hA hz)) (hc x hx) e ▸ hz)

/-! ### The two runs -/

/-- The common hypotheses: two generated branches, the second one in a new scale. -/
structure Two (c : ℝ≥0) (g g' : Geometry) : Prop where
  ne : c ≠ 0
  hg : Gen g
  hg' : Gen g'
  sc : Scal c g g'

variable {c : ℝ≥0} {g g' : Geometry}

theorem sq_pos (hc : c ≠ 0) : 0 < √(c : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))

namespace Two
variable (T : Two c g g')
include T

/-- The scale of the space. -/
theorem a_pos : 0 < √(c : ℝ) := sq_pos T.ne

omit T in
theorem sq : √(c : ℝ) ^ 2 = c := Real.sq_sqrt c.2

/-- The automorphism of the disk which carries the new run to the old one. -/
def aut : DiskAut := sg (√(c : ℝ)) T.a_pos

theorem drv_eq : drv g' = fun s => drv g (√(c : ℝ) ^ 2 * s) / √(c : ℝ) := by
  funext s
  show g'.driver s.toNNReal = g.driver (√(c : ℝ) ^ 2 * s).toNNReal / √(c : ℝ)
  rw [T.sc.driver, Two.sq, Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe, div_eq_inv_mul]

theorem im_pos {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ ((√(c : ℝ) : ℂ) * w).im := by simpa using mul_nonneg T.a_pos.le hw

theorem memH {w : ℂ} (hw : w ∈ H) : (√(c : ℝ) : ℂ) * w ∈ H := by
  show 0 < ((√(c : ℝ) : ℂ) * w).im
  simpa using mul_pos T.a_pos hw

theorem aut_cayley {w : ℂ} (hw : 0 ≤ w.im) : autMap T.aut (cayley w) = cayley ((√(c : ℝ) : ℂ) * w) := sg_cayley _ hw

theorem trace (h h' : S04.StripField) (s : ℝ≥0) :
    autMap T.aut (parentTrace (fieldParent h') g' s) = parentTrace (fieldParent h) g (c * s) := by
  rw [P106.trace_half h' T.hg'.tame, P106.trace_half h T.hg.tame, T.aut_cayley (T.hg'.tame.2 s), T.sc.full, ← mul_assoc]
  have : (√(c : ℝ) : ℂ) * (((√(c : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ T.a_pos.ne', Complex.ofReal_one]
  rw [this, one_mul]

omit T in
theorem trace_mem (h : S04.StripField) {g : Geometry} (hg : Gen g) (s : ℝ≥0) : ‖parentTrace (fieldParent h) g s‖ ≤ 1 := by
  rw [P106.trace_half h hg.tame]; exact cayley_le (hg.tame.2 s)

omit T in
theorem Icc_scale (hc : c ≠ 0) (s : ℝ≥0) : (fun t => c * t) '' Icc 0 s = Icc 0 (c * s) := by
  have hc' : 0 < c := pos_iff_ne_zero.2 hc
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨zero_le, mul_le_mul_right hr.2 c⟩
  · rintro ⟨-, h⟩
    exact ⟨c⁻¹ * t, ⟨zero_le, (inv_mul_le_iff₀ hc').2 h⟩, mul_inv_cancel_left₀ hc t⟩

theorem compl (h h' : S04.StripField) (s : ℝ≥0) :
    autMap T.aut '' complementAt (fieldParent h') g' s = complementAt (fieldParent h) g (c * s) := by
  have e : autMap T.aut '' (parentTrace (fieldParent h') g' '' Icc 0 s) = parentTrace (fieldParent h) g '' Icc 0 (c * s) := by
    rw [← Icc_scale T.ne, image_image, image_image]
    exact image_congr fun t _ => T.trace h h' t
  unfold complementAt
  rw [← e]
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    have hw1 := mem_ball_zero_iff.1 hw
    refine ⟨mem_ball_zero_iff.2 (P88.autMap_lt _ hw1), ?_⟩
    rintro ⟨v, ⟨t, ht, rfl⟩, k⟩
    exact hw' ⟨t, ht, P88.aut_inj _ (Two.trace_mem h' T.hg' t) hw1.le k⟩
  · rintro ⟨hz, hz'⟩
    have hz1 := mem_ball_zero_iff.1 hz
    refine ⟨autMap (P88.autI T.aut) z, ⟨mem_ball_zero_iff.2 (P88.autMap_lt _ hz1), fun k => hz' ⟨_, k, ?_⟩⟩, P88.autMap_autI _ hz1.le⟩
    exact P88.autMap_autI _ hz1.le

theorem dom_scale (s : ℝ≥0) {w : ℂ} : w ∈ dom g' s ↔ (√(c : ℝ) : ℂ) * w ∈ dom g (c * s) := by
  have h1 : (√(c : ℝ) : ℂ) * w ∈ H ↔ w ∈ H := by
    show 0 < ((√(c : ℝ) : ℂ) * w).im ↔ 0 < w.im
    simp [T.a_pos]
  unfold dom
  have h2 := QuantumZipper.LoewnerAlgebra.mem_fwdHull_scale_iff (drv g) T.a_pos (NNReal.coe_nonneg s) w
  have e : √(c : ℝ) ^ 2 * (s : ℝ) = ((c * s : ℝ≥0) : ℝ) := by rw [Two.sq, NNReal.coe_mul]
  rw [e] at h2
  rw [Set.mem_sdiff, Set.mem_sdiff, h1, T.drv_eq]
  exact and_congr Iff.rfl (not_congr h2)

theorem target (h h' : S04.StripField) (s : ℝ≥0) :
    autMap T.aut '' targetComponent (fieldParent h') g' s = targetComponent (fieldParent h) g (c * s) := by
  rw [P106.target_eq h' T.hg', P106.target_eq h T.hg, image_image]
  have hinv : (√(c : ℝ) : ℂ) * ((√(c : ℝ) : ℂ))⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 T.a_pos.ne')
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, (T.dom_scale s).1 hw, (T.aut_cayley (show 0 < w.im from hw.1).le).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have e : (√(c : ℝ) : ℂ) * (((√(c : ℝ) : ℂ))⁻¹ * w) = w := by rw [← mul_assoc, hinv, one_mul]
    have h1 : ((√(c : ℝ) : ℂ))⁻¹ * w ∈ dom g' s := (T.dom_scale s).2 (by rwa [e])
    exact ⟨_, h1, by show autMap T.aut (cayley _) = _; rw [T.aut_cayley (show 0 < (((√(c : ℝ) : ℂ))⁻¹ * w).im from h1.1).le, e]⟩

omit T in
theorem target_sub (h : S04.StripField) {g : Geometry} (hg : Gen g) (s : ℝ≥0) : targetComponent (fieldParent h) g s ⊆ IGBlueprint.D :=
  by
  rw [P106.target_eq h hg]
  rintro _ ⟨w, hw, rfl⟩
  exact P106.cayley_bij.mapsTo hw.1

theorem mem_target (h h' : S04.StripField) (s : ℝ≥0) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    autMap T.aut q ∈ targetComponent (fieldParent h) g (c * s) ↔ q ∈ targetComponent (fieldParent h') g' s := by
  rw [← T.target h h']
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨z, hz, e⟩
  have h1 := Two.target_sub h' T.hg' s hz
  exact P88.aut_inj _ (mem_ball_zero_iff.1 h1).le (mem_ball_zero_iff.1 hq).le e ▸ hz

theorem birth (h h' : S04.StripField) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    birthTime (fieldParent h) g (autMap T.aut q) = c * birthTime (fieldParent h') g' q := by
  unfold birthTime
  rw [ENNReal.mul_iInf_of_ne (by simpa using T.ne) ENNReal.coe_ne_top]
  refine le_antisymm (le_iInf fun s => ?_) (le_iInf fun s => ?_)
  · refine (iInf_le _ ⟨c * s.1, fun k => s.2 ((T.mem_target h h' s.1 hq).1 k)⟩).trans (le_of_eq ?_)
    exact ENNReal.coe_mul _ _
  · have e : c * (c⁻¹ * s.1) = s.1 := mul_inv_cancel_left₀ T.ne _
    refine (iInf_le _ ⟨c⁻¹ * s.1, fun k => s.2 (by rw [← e]; exact (T.mem_target h h' _ hq).2 k)⟩).trans (le_of_eq ?_)
    show (c : ℝ≥0∞) * ((c⁻¹ * s.1 : ℝ≥0) : ℝ≥0∞) = _
    rw [← ENNReal.coe_mul, e]

theorem birth_nn (h h' : S04.StripField) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    (birthTime (fieldParent h) g (autMap T.aut q)).toNNReal = c * (birthTime (fieldParent h') g' q).toNNReal := by
  rw [T.birth h h' hq, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

theorem birth_top (h h' : S04.StripField) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    birthTime (fieldParent h) g (autMap T.aut q) < ⊤ ↔ birthTime (fieldParent h') g' q < ⊤ := by
  rw [T.birth h h' hq]
  constructor
  · intro k
    refine lt_top_iff_ne_top.2 fun e => ?_
    rw [e, ENNReal.mul_top (by simpa using T.ne)] at k
    exact lt_irrefl _ k
  · exact fun k => ENNReal.mul_lt_top ENNReal.coe_lt_top k

theorem born (h h' : S04.StripField) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    autMap T.aut '' bornRegion (fieldParent h') g' q = bornRegion (fieldParent h) g (autMap T.aut q) := by
  unfold bornRegion
  rw [aut_image_comp T.aut (A := complementAt (fieldParent h') g' _) sdiff_subset q hq, T.compl h h', T.birth_nn h h' hq]

end Two

end CriticalFK.P105
