import CriticalFK.P101Statements
import GMCTilings.Skorokhod.Discretize

/-! P101: the repaired J1 topology comes from a pseudometric; discretized paths converge to the path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P101
open CriticalFK.S05

variable {M : ℝ≥0} {x y z w : LengthPath} {δ δ' ε : ℝ}

theorem J1Close.nonneg (h : J1Close M z w δ) : 0 ≤ δ := by
  obtain ⟨e, h1, -⟩ := h; exact (abs_nonneg _).trans (h1 0)

theorem J1Close.of_uniform (hδ : 0 ≤ δ) (h : ∀ t ≤ M, dist (z.val t) (w.val t) ≤ δ) : J1Close M z w δ :=
  ⟨OrderIso.refl _, fun u => by simpa using hδ, fun u => h _ (mul_le_of_le_one_right zero_le u.2.2)⟩

/-- The value of a path at the time `M u`. -/
def ev (M : ℝ≥0) (z : LengthPath) (u : unitInterval) : Split := z.val (M * ⟨u.val, u.property.1⟩)

theorem J1Close.symm (h : J1Close M z w δ) : J1Close M w z δ := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨e.symm, fun u => ?_, fun u => ?_⟩
  · have h3 := h1 (e.symm u)
    have e1 : (e (e.symm u) : ℝ) = u := congrArg Subtype.val (e.apply_symm_apply u)
    rw [e1] at h3
    rw [abs_sub_comm_mul] at h3
    exact h3
  · have h3 : dist (ev M z (e.symm u)) (ev M w (e (e.symm u))) ≤ δ := h2 (e.symm u)
    rw [dist_comm, e.apply_symm_apply] at h3
    exact h3
where
  abs_sub_comm_mul {a b c : ℝ} : |a * (b - c)| = |a * (c - b)| := by rw [abs_mul, abs_mul, abs_sub_comm]

theorem J1Close.trans (h : J1Close M x y δ) (h' : J1Close M y z δ') : J1Close M x z (δ + δ') := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine ⟨e.trans e', fun u => ?_, fun u => (dist_triangle _ _ _).trans (add_le_add (h2 u) (h2' (e u)))⟩
  have := abs_add_le ((M : ℝ) * ((e u).val - u.val)) ((M : ℝ) * ((e' (e u)).val - (e u).val))
  rw [← mul_add] at this
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add (h1 u) (h1' (e u))))
  congr 1
  show (M : ℝ) * ((e' (e u)).val - u.val) = _
  ring

/-- The length paths, with the J1 pseudometric up to time `M`. -/
def JP (_ : ℝ≥0) : Type := LengthPath

instance : PseudoEMetricSpace (JP M) where
  edist z w := ⨅ δ : {δ : ℝ≥0 // J1Close M z w δ}, (δ.val : ℝ≥0∞)
  edist_self z := le_antisymm (iInf_le_of_le ⟨0, J1Close.of_uniform (by simp) (by simp)⟩ (by simp)) zero_le
  edist_comm z w := le_antisymm (le_iInf fun δ => iInf_le_of_le ⟨δ.1, δ.2.symm⟩ le_rfl)
    (le_iInf fun δ => iInf_le_of_le ⟨δ.1, δ.2.symm⟩ le_rfl)
  edist_triangle x y z := by
    refine ENNReal.le_iInf_add_iInf fun δ δ' => ?_
    refine iInf_le_of_le ⟨δ.1 + δ'.1, by simpa using δ.2.trans δ'.2⟩ (by simp)

theorem edist_lt (z w : JP M) : edist z w < ENNReal.ofReal ε ↔ ∃ δ < ε, J1Close M z w δ := by
  show (⨅ δ : {δ : ℝ≥0 // J1Close M z w δ}, (δ.val : ℝ≥0∞)) < _ ↔ _
  rw [iInf_lt_iff]
  constructor
  · rintro ⟨δ, h⟩
    exact ⟨δ.1, by rwa [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at h, δ.2⟩
  · rintro ⟨δ, h, h'⟩
    refine ⟨⟨⟨δ, h'.nonneg⟩, h'⟩, ?_⟩
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
    exact h

theorem edist_le (h : J1Close M z w δ) : @edist (JP M) _ z w ≤ ENNReal.ofReal δ :=
  iInf_le_of_le ⟨⟨δ, h.nonneg⟩, h⟩ (by rw [ENNReal.ofReal_eq_coe_nnreal h.nonneg]; exact le_rfl)

theorem topology_eq : j1TopologyFixed M = (inferInstance : TopologicalSpace (JP M)) := by
  have hb : ∀ (z : JP M) ε, {w : JP M | edist w z < ENNReal.ofReal ε} = j1BallFixed M z ε := fun z ε => by
    ext w; rw [mem_ofPred_eq, edist_comm, edist_lt]; rfl
  refine le_antisymm (fun U hU => ?_) (le_generateFrom ?_)
  · have : U = ⋃ p : {p : LengthPath × ℝ // 0 < p.2 ∧ j1BallFixed M p.1 p.2 ⊆ U}, j1BallFixed M p.1.1 p.1.2 := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun p => p.2.2)
      obtain ⟨r, hr, h⟩ := (EMetric.isOpen_iff (α := JP M)).1 hU z hz
      obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ r := by
        rcases eq_or_ne r ⊤ with rfl | ht
        · exact ⟨1, one_pos, le_top⟩
        · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' ht, by rw [ENNReal.ofReal_toReal ht]⟩
      refine mem_iUnion.2 ⟨⟨(z, ε), hε, ?_⟩, ⟨0, hε, J1Close.of_uniform le_rfl (by simp)⟩⟩
      exact (hb z ε).symm.subset.trans fun w hw => h (lt_of_lt_of_le hw hεr)
    rw [this]
    let _ : TopologicalSpace LengthPath := j1TopologyFixed M
    exact isOpen_iUnion fun p => TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, p.2.1, rfl⟩
  · rintro _ ⟨z, ε, -, rfl⟩
    exact (hb z ε) ▸ (Metric.isOpen_eball (α := JP M) (x := z) (r := ENNReal.ofReal ε))

end CriticalFK.P101
