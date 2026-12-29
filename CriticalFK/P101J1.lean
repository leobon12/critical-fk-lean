import CriticalFK.P101J1Metric
import GMCTilings.Skorokhod.Topology

/-! P101: the Borel sigma-algebra of the repaired J1 topology is that of the stopped evaluations. -/
noncomputable section
open Set Filter Topology MeasureTheory GMCTilings
open scoped NNReal ENNReal
namespace CriticalFK.P101
open CriticalFK.S05

variable {M : ℝ≥0} {δ ε : ℝ}

/-! ## Paths in the Euclidean plane -/

def toE (p : Split) : EuclideanSpace ℝ (Fin 2) := !₂[p.1, p.2]
def ofE (p : EuclideanSpace ℝ (Fin 2)) : Split := (p 0, p 1)

theorem continuous_toE : Continuous toE := by unfold toE; fun_prop
theorem continuous_ofE : Continuous ofE := by unfold ofE; fun_prop

theorem dist_le_toE (p q : Split) : dist p q ≤ dist (toE p) (toE q) := by
  have key : ∀ i, dist (toE p i) (toE q i) ≤ dist (toE p) (toE q) := fun i => by
    rw [EuclideanSpace.dist_eq]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => dist (toE p i) (toE q i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Prod.dist_eq]
  exact max_le (by simpa [toE] using key 0) (by simpa [toE] using key 1)

theorem partition (z : LengthPath) (K : ℝ≥0) (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ u v, u ≤ K → v ≤ K → (∀ f ∈ F, f ≤ u ↔ f ≤ v) → dist (z.val u) (z.val v) < ε := by
  obtain ⟨F, hF⟩ := CadlagPath.exists_partition ⟨fun t => toE (z.val t), z.2.continuous_comp continuous_toE⟩ K hε
  exact ⟨F, fun u v hu hv h => (dist_le_toE _ _).trans_lt (hF u v hu hv h)⟩

/-! ## Step paths -/

/-- The step path with the values `v` on the grid of mesh `h`. -/
def stepLP (h : ℝ≥0) (v : ℕ → Split) : LengthPath :=
  ⟨fun t => v ⌊t / h⌋₊, by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · exact (isCadlag_stepFun (pos_iff_ne_zero.2 hh) fun j => toE (v j)).continuous_comp continuous_ofE⟩

def grid (M : ℝ≥0) (n : ℕ) : ℝ≥0 := M / (n + 1)

def discLP (M : ℝ≥0) (n : ℕ) (z : LengthPath) : LengthPath := stepLP (grid M n) fun j => z.val (min (j * grid M n) M)

/-- The path as a point of the space with the J1 topology. -/
def toJP (M : ℝ≥0) (z : LengthPath) : JP M := z

theorem continuous_stepLP (h : ℝ≥0) : Continuous fun v : ℕ → Split => toJP M (stepLP h v) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine (EMetric.tendsto_nhds (α := JP M)).2 fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨r, by exact_mod_cast h1, by simpa using h2⟩
  have hev : ∀ᶠ v' in 𝓝 v, ∀ j ∈ Finset.range (⌊M / h⌋₊ + 1), dist (v' j) (v j) < r :=
    (Finset.range _).eventually_all.2 fun j _ => Metric.tendsto_nhds.1 ((continuous_apply j).tendsto v) r hr
  filter_upwards [hev] with v' hv'
  refine (edist_le (J1Close.of_uniform hr.le fun t ht => (hv' _ ?_).le)).trans_lt hrε
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ht zero_le)))

/-- **Discretizations are close to the path.** -/
theorem disc_close (z : LengthPath) (hM : 0 < M) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, J1Close M z (discLP M n z) ε := by
  classical
  obtain ⟨F, hF⟩ := partition z M hε
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ (Real.exp η - 1) * M ≤ ε := by
    have h : Tendsto (fun η : ℝ => (Real.exp η - 1) * M) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (Real.exp η - 1) * M := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨η, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, le_of_lt h1⟩
  obtain ⟨δ, hδ, hmove⟩ := exists_timeChange ((insert M F).filter (0 < ·)) (fun f hf => (Finset.mem_filter.1 hf).2) hη
  have hgrid : Tendsto (fun n => (grid M n : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M : ℝ)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp [grid, div_eq_mul_inv]
  filter_upwards [hgrid.eventually (gt_mem_nhds hδ)] with n hn
  set h := grid M n with hh
  have h0 : 0 < h := by rw [hh, grid]; positivity
  obtain ⟨l, hl, hlF⟩ := hmove (fun f => (⌈f / h⌉₊ : ℝ≥0) * h) (by
    intro f _
    have h1 : f / h * h = f := div_mul_cancel₀ _ h0.ne'
    have h2 : f / h ≤ (⌈f / h⌉₊ : ℝ≥0) := Nat.le_ceil _
    have h3 : ((⌈f / h⌉₊ : ℝ≥0) : ℝ) < ((f / h : ℝ≥0) : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (zero_le : (0 : ℝ≥0) ≤ f / h)
      exact_mod_cast this
    have h1' : ((f / h : ℝ≥0) : ℝ) * h = f := by exact_mod_cast h1
    have h2' : ((f / h : ℝ≥0) : ℝ) ≤ ((⌈f / h⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast h2
    have h0' : (0 : ℝ) < h := by exact_mod_cast h0
    have h4 : (((⌈f / h⌉₊ : ℝ≥0) * h : ℝ≥0) : ℝ) = ((⌈f / h⌉₊ : ℝ≥0) : ℝ) * h := by push_cast; ring
    rw [h4, abs_lt]
    constructor <;> nlinarith)
  have hlM : l M = M := by
    rw [hlF M (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hM⟩)]
    have : M / h = ((n + 1 : ℕ) : ℝ≥0) := by
      rw [hh, grid]; push_cast; field_simp
    rw [this, Nat.ceil_natCast, ← this, div_mul_cancel₀ _ h0.ne']
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : ∀ (k : ℝ≥0 ≃o ℝ≥0), k M = M → ∀ u : unitInterval, (k (M * ⟨u.val, u.2.1⟩) : ℝ) / M ∈ unitInterval :=
    fun k hk u => ⟨by positivity, (div_le_one hMr).2 (by
      have : k (M * ⟨u.val, u.2.1⟩) ≤ k M := k.monotone (mul_le_of_le_one_right zero_le u.2.2)
      rw [hk] at this; exact_mod_cast this)⟩
  have hlM' : l.symm M = M := by rw [OrderIso.symm_apply_eq, hlM]
  have hcancel : ∀ (x : ℝ≥0) (hx : (x : ℝ) / M ∈ unitInterval), (M * ⟨(x : ℝ) / M, hx.1⟩ : ℝ≥0) = x := fun x hx =>
    Subtype.ext (mul_div_cancel₀ (x : ℝ) hMr.ne')
  let e : unitInterval ≃o unitInterval :=
    { toFun := fun u => ⟨_, hle l hlM u⟩
      invFun := fun u => ⟨_, hle l.symm hlM' u⟩
      left_inv := fun u => Subtype.ext (by
        show ((l.symm (M * ⟨_, _⟩) : ℝ≥0) : ℝ) / M = u
        rw [hcancel _ (hle l hlM u), l.symm_apply_apply]
        exact mul_div_cancel_left₀ _ hMr.ne')
      right_inv := fun u => Subtype.ext (by
        show ((l (M * ⟨_, _⟩) : ℝ≥0) : ℝ) / M = u
        rw [hcancel _ (hle l.symm hlM' u), l.apply_symm_apply]
        exact mul_div_cancel_left₀ _ hMr.ne')
      map_rel_iff' := fun {u v} => by
        show ((l _ : ℝ≥0) : ℝ) / M ≤ ((l _ : ℝ≥0) : ℝ) / M ↔ _
        rw [div_le_div_iff_of_pos_right hMr, NNReal.coe_le_coe, l.le_iff_le]
        exact mul_le_mul_iff_right₀ hM }
  refine ⟨e, fun u => ?_, fun u => ?_⟩
  · show |(M : ℝ) * ((l (M * ⟨u.val, u.2.1⟩) : ℝ) / M - u.val)| ≤ ε
    have h1 := abs_apply_sub_le hl hη.le (M * ⟨u.val, u.2.1⟩)
    have h2 : (M : ℝ) * ((l (M * ⟨u.val, u.2.1⟩) : ℝ) / M - u.val) = (l (M * ⟨u.val, u.2.1⟩) : ℝ) - ((M * ⟨u.val, u.2.1⟩ : ℝ≥0) : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hMr.ne']; rfl
    rw [h2]
    refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith [Real.add_one_le_exp η])) hηε)
    exact mul_le_of_le_one_right hMr.le u.2.2
  · have h1 : (M * ⟨(e u).val, (e u).property.1⟩ : ℝ≥0) = l (M * ⟨u.val, u.2.1⟩) := hcancel _ (hle l hlM u)
    rw [h1]
    set t : ℝ≥0 := M * ⟨u.val, u.2.1⟩ with ht
    have htM : t ≤ M := mul_le_of_le_one_right zero_le u.2.2
    have hltM : l t ≤ M := (l.monotone htM).trans_eq hlM
    show dist (z.val t) (z.val (min (⌊l t / h⌋₊ * h) M)) ≤ ε
    have h2 : (⌊l t / h⌋₊ : ℝ≥0) * h ≤ l t := by
      rw [← le_div_iff₀ h0]; exact Nat.floor_le zero_le
    rw [min_eq_left (h2.trans hltM)]
    refine (hF t _ htM (h2.trans hltM) fun f hf => ?_).le
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · rw [← CadlagPath.ceil_mul_le_iff h0, ← hlF f (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hf, pos_iff_ne_zero.2 hf0⟩)]
      exact l.le_iff_le.symm

theorem tendsto_disc (z : LengthPath) : Tendsto (fun n => toJP M (discLP M n z)) atTop (𝓝 (toJP M z)) := by
  refine (EMetric.tendsto_nhds (α := JP M)).2 fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨r, by exact_mod_cast h1, by simpa using h2⟩
  have : ∀ᶠ n : ℕ in atTop, J1Close M z (discLP M n z) r := by
    rcases eq_or_ne M 0 with rfl | hM
    · refine Eventually.of_forall fun n => J1Close.of_uniform hr.le fun t ht => ?_
      obtain rfl : t = 0 := le_antisymm ht zero_le
      simpa [discLP, stepLP] using hr.le
    · exact disc_close z (pos_iff_ne_zero.2 hM) hr
  filter_upwards [this] with n hn
  rw [edist_comm]
  exact (edist_le hn).trans_lt hrε

/-! ## The two inclusions -/

instance : MeasurableSpace (JP M) := borel _
instance : BorelSpace (JP M) := ⟨rfl⟩

theorem measurable_id : Measurable[prefixSigma M, borel (JP M)] (toJP M) := by
  let _ : MeasurableSpace LengthPath := prefixSigma M
  refine measurable_of_tendsto_metrizable (β := JP M) (f := fun n (z : LengthPath) => toJP M (discLP M n z)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun z => tendsto_disc z)
  refine (continuous_stepLP (M := M) (grid M n)).measurable.comp (measurable_pi_iff.2 fun j => ?_)
  exact (measurable_pi_apply (j * grid M n)).comp (comap_measurable (fun z => stoppedPath z M))

theorem eval_end (z w : JP M) : edist ((z : LengthPath).val M) ((w : LengthPath).val M) ≤ edist z w := by
  refine le_iInf fun δ => ?_
  obtain ⟨e, -, h⟩ := δ.2
  have h1 : dist (ev M z ⊤) (ev M w (e ⊤)) ≤ δ.1 := h ⊤
  rw [e.map_top] at h1
  unfold ev at h1
  have h3 : (M * ⟨((⊤ : unitInterval) : ℝ), (⊤ : unitInterval).2.1⟩ : ℝ≥0) = M := mul_one M
  rw [h3] at h1
  rw [edist_nndist]
  exact_mod_cast h1

theorem isClosed_Ioo (a b : ℝ≥0) (hb : b ≤ M) {C : Set Split} (hC : IsClosed C) :
    IsClosed {z : JP M | ∀ r, a < r → r < b → (z : LengthPath).val r ∈ C} := by
  rw [← isOpen_compl_iff, EMetric.isOpen_iff]
  intro z hz
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hz
  obtain ⟨r, har, hrb, hr⟩ := hz
  have hM : 0 < M := (zero_le.trans_lt hrb).trans_le hb
  obtain ⟨ρ, hρ, hb'⟩ := Metric.isOpen_iff.1 hC.isOpen_compl _ hr
  have h1 : (0 : ℝ) < r - a := sub_pos.2 (by exact_mod_cast har)
  have h2 : (0 : ℝ) < b - r := sub_pos.2 (by exact_mod_cast hrb)
  refine ⟨ENNReal.ofReal (min ρ (min (r - a) (b - r))), by simp [hρ, h1, h2], fun w hw => ?_⟩
  rw [Metric.mem_eball, edist_comm, edist_lt] at hw
  obtain ⟨δ, hδ, e, he1, he2⟩ := hw
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hu : (r : ℝ) / M ∈ unitInterval :=
    ⟨by positivity, (div_le_one hMr).2 (by exact_mod_cast (hrb.le.trans hb))⟩
  have e1 := he1 ⟨_, hu⟩
  have e2 := he2 ⟨_, hu⟩
  have e3 : (M * ⟨(r : ℝ) / M, hu.1⟩ : ℝ≥0) = r := Subtype.ext (mul_div_cancel₀ (r : ℝ) hMr.ne')
  rw [e3] at e2
  set r' : ℝ≥0 := M * ⟨(e ⟨_, hu⟩).val, (e ⟨_, hu⟩).property.1⟩ with hr'
  have e4 : (r' : ℝ) - r = M * ((e ⟨_, hu⟩).val - (r : ℝ) / M) := by
    rw [mul_sub, mul_div_cancel₀ _ hMr.ne']; rfl
  rw [← e4, abs_le] at e1
  have hδ1 := hδ.trans_le (min_le_left _ _)
  have hδ2 := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine fun h => hb' (show (w : LengthPath).val r' ∈ Metric.ball _ ρ by
    rw [Metric.mem_ball, dist_comm]; exact e2.trans_lt hδ1) (h r' ?_ ?_)
  · have : (a : ℝ) < r' := by linarith
    exact_mod_cast this
  · have : (r' : ℝ) < b := by linarith
    exact_mod_cast this

theorem measurable_eval (s : ℝ≥0) (hs : s ≤ M) : Measurable fun z : JP M => (z : LengthPath).val s := by
  rcases hs.eq_or_lt with rfl | hs
  · exact (LipschitzWith.of_edist_le (f := fun z : JP s => (z : LengthPath).val s) eval_end).continuous.measurable
  refine measurable_of_isClosed fun C hC => ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have hCm : ∀ m : ℕ, IsClosed {v : Split | Metric.infDist v C ≤ 1 / ((m : ℝ) + 1)} := fun m =>
    isClosed_le (Metric.continuous_infDist_pt C) continuous_const
  have hset : (fun z : JP M => (z : LengthPath).val s) ⁻¹' C = ⋂ m : ℕ, ⋃ n : ℕ,
      {z : JP M | ∀ r, s < r → r < min (s + CadlagPath.mesh n) M →
        (z : LengthPath).val r ∈ {v : Split | Metric.infDist v C ≤ 1 / ((m : ℝ) + 1)}} := by
    ext z
    simp only [mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hR := (z : LengthPath).2.isRightContinuous s
    constructor
    · intro hx m
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨hi, hhi, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hR.tendsto.eventually (Metric.ball_mem_nhds _ hm))
      have hgap : (0 : ℝ) < (hi : ℝ) - s := sub_pos.2 (by exact_mod_cast hhi)
      obtain ⟨n, hn⟩ := (CadlagPath.tendsto_mesh.eventually (gt_mem_nhds hgap)).exists
      refine ⟨n, fun r hr1 hr2 => ?_⟩
      have hr3 : r < hi := by
        have h1 : (r : ℝ) < s + CadlagPath.mesh n := by exact_mod_cast hr2.trans_le (min_le_left _ _)
        have h2 : (r : ℝ) < hi := by linarith
        exact_mod_cast h2
      exact (Metric.infDist_le_dist_of_mem hx).trans (le_of_lt (hsub ⟨hr1, hr3⟩))
    · intro hx
      have hzero : Metric.infDist ((z : LengthPath).val s) C = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ξ hξ => ?_) Metric.infDist_nonneg
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hξ
        obtain ⟨n, hn⟩ := hx m
        have hlt : s < min (s + CadlagPath.mesh n) M := lt_min (lt_add_of_pos_right _ (CadlagPath.mesh_pos n)) hs
        have hlim := (Metric.continuous_infDist_pt C).continuousAt.tendsto.comp hR.tendsto
        have := le_of_tendsto hlim (by
          filter_upwards [Ioo_mem_nhdsGT hlt] with r hr
          exact hn r hr.1 hr.2)
        linarith
      exact (hC.mem_iff_infDist_zero hne).2 hzero
  rw [hset]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => (isClosed_Ioo _ _ (min_le_right _ _) (hCm m)).measurableSet

/-- **J1/evaluation agreement**, for the repaired J1 topology. -/
theorem J1SigmaAgreementFixed_of : J1SigmaAgreementFixed := by
  intro M
  rw [topology_eq]
  show (borel (JP M) : MeasurableSpace (JP M)) = prefixSigma M
  refine le_antisymm (fun s hs => ?_) ?_
  · exact measurable_id (M := M) hs
  · refine measurable_iff_comap_le (m₁ := borel (JP M)).1 (measurable_pi_iff.2 fun t => ?_)
    exact measurable_eval (M := M) (min t M) (min_le_right _ _)

end CriticalFK.P101
#print axioms CriticalFK.P101.J1SigmaAgreementFixed_of
