import CriticalFK.P485Loops
import CriticalFK.P485Proxy
import CriticalFK.P485Power
import CriticalFK.S06StatementsImages
import CriticalFK.P131Mark

/-! P485: `S48.TreeMesh` (p. 66): almost surely all cells of a late generation are small. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P485
open S48 S04 S06
open IGBlueprint (points dWin)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {p : ℝ} {H : DiskState → ℝ≥0∞}

/-- The proxy in the disk of a sample. -/
abbrev px (T : TreeSpace Ω) (ω : Ω) : ℂ → ℂ → ℝ≥0∞ := unitProxy 2 (T.disk ω).1.1.1

/-- What is used at one node. -/
structure Nice (T : TreeSpace Ω) (H : DiskState → ℝ≥0∞) (ω : Ω) : Prop where
  geo : StepGeometry (T.step ω)
  prox : ProxyStep (T.step ω)
  scale : ∀ n, 0 < S07.jumpSize (T.path ω) n → ∀ q : InteriorPath (points dWin),
    length (unitProxy 2 (S08.scaleDisk (S07.jumpSize (T.path ω) n ^ 2) (T.disk (T.shift n ω)).1.1).1) q.1 0 1 ≤
      ENNReal.ofReal (S07.jumpSize (T.path ω) n ^ xi0) * length (px T (T.shift n ω)) q.1 0 1
  image : ImageBound 2 (T.disk ω).1.1.1 boundaryCircle (H (T.disk ω).1.1)

lemma Chart.conf {f : ℂ → ℂ} (h : Chart f) : Conf f dWin dWin := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [P131.points_dWin]
  exacts [h.diff, h.inj, h.ball]

/-- The rule for the lengths of paths, for every address. -/
lemma rul_fm (h : ∀ a, Nice T H (sh T a ω)) {a : List ℕ} (ha : Pr T a ω) :
    Rul (px T ω) (px T (sh T a ω)) (fm T a ω) (len T a ω ^ xi0) := by
  induction a generalizing ω with
  | nil =>
    have := rul_id (D := px T ω)
    change Rul (px T ω) (px T ω) id ((1 : ℝ) ^ xi0)
    rwa [Real.one_rpow]
  | cons n a ih =>
    have h0 : Nice T H ω := h []
    have hF : Fine T ω := fun a => (h a).geo
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ha.1
    have hl := per_pos h0.geo ha.1
    have e := (piece_jump h0.geo hc).1
    have h1 := h0.prox n c hc
    rw [e] at h1
    have h2 := rul_step (D' := px T (T.shift n ω)) h1 (h0.scale n hl) (Real.rpow_nonneg hl.le _)
    have h3 := h2.comp (ih (fun a => h (n :: a)) ha.2) (Real.rpow_nonneg hl.le _) (map_chart h0.geo ha.1).conf
      (fm_chart (hF.shift n) ha.2).conf
    rw [← Real.mul_rpow hl.le (len_pos (hF.shift n) ha.2).le] at h3
    exact h3

/-- **Only finitely many cells which are reached by negative pieces are large.** -/
lemma negative_finite (h : ∀ a, Nice T H (sh T a ω)) (hp : 0 < p)
    (hI : InteriorMetric (points dWin) (px T ω))
    (hlow : ∀ n : ℕ, 0 < lowerCost (points dWin) (px T ω) (1 / ((n : ℝ) + 1) / 2))
    (hfin : ∀ c : ℝ≥0∞, c ≠ 0 → {a | c ≤ Ph T p (fun ω => H (T.disk ω).1.1 ^ (p / xi0)) a ω}.Finite) {ε : ℝ} (hε : 0 < ε) :
    {a | Ng T a ω ∧ ENNReal.ofReal ε ≤ ediam (fm T a ω '' closedBall 0 1)}.Finite := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  have hM : 0 < p / xi0 := div_pos hp hx
  have hF : Fine T ω := fun a => (h a).geo
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx0, hx1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hlow n)
  have ht : (0 : ℝ) < x := by exact_mod_cast hx0
  refine (hfin (ENNReal.ofReal ((x : ℝ) / 8) ^ (p / xi0))
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne').subset ?_
  rintro a ⟨h1, h2⟩
  by_contra h3
  have hl := len_pos hF h1.pr
  have h4 : ENNReal.ofReal (len T a ω ^ xi0) * H (T.disk (sh T a ω)).1.1 ≤ ENNReal.ofReal ((x : ℝ) / 8) := by
    rw [mem_ofPred_eq, not_le, Ph_eq hF h1] at h3
    have e : ENNReal.ofReal (len T a ω ^ p) = ENNReal.ofReal (len T a ω ^ xi0) ^ (p / xi0) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hl _), ← Real.rpow_mul hl.le, mul_div_cancel₀ _ hx.ne']
    rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ hM.le] at h3
    exact ((ENNReal.rpow_lt_rpow_iff hM).1 h3).le
  have hC := fm_chart hF h1.pr
  have := cell_small (ε := 1 / ((n : ℝ) + 1)) (by positivity) ht hC.conf hC.cont (Real.rpow_pos_of_pos hl _)
    (rul_fm h h1.pr) hI (by rwa [ENNReal.ofReal_coe_nnreal]) (h a).image h4
  exact absurd h2 (not_le.2 (this.trans_le (ENNReal.ofReal_le_ofReal hn.le)))

/-- A small set has a small image. -/
lemma small_image {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S ⊆ closedBall (0 : ℂ) 1, ENNReal.ofReal ε ≤ ediam (f '' S) → ENNReal.ofReal δ ≤ ediam S := by
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun S hS h1 => not_lt.1 fun h2 => ?_⟩
  have : ediam (f '' S) ≤ ENNReal.ofReal (ε / 2) := by
    refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h3 : edist x y < ENNReal.ofReal δ := (edist_le_ediam_of_mem hx hy).trans_lt h2
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at h3
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h x (hS hx) y (hS hy) h3).le
  exact absurd (h1.trans this) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))

/-- The closed cell of an address, empty if the address is not present. -/
def Cl (T : TreeSpace Ω) (ω : Ω) (a : List ℕ) : Set ℂ := if Pr T a ω then fm T a ω '' closedBall 0 1 else ∅

lemma Cl_pos {a : List ℕ} (h : Pr T a ω) : Cl T ω a = fm T a ω '' closedBall 0 1 := ite_eq_left h

lemma Cl_large {a : List ℕ} {ε : ℝ} (hε : 0 < ε) (h : ENNReal.ofReal ε ≤ ediam (Cl T ω a)) : Pr T a ω := by
  by_contra hn
  rw [Cl, ite_eq_right hn, ediam_empty] at h
  exact absurd h (not_le.2 (ENNReal.ofReal_pos.2 hε))

/-- The cells form a tree with small rays. -/
theorem nested_null (h : Fine T ω) (hN : ∀ a, ∀ ε > 0,
    {b | Ng T b (sh T a ω) ∧ ENNReal.ofReal ε ≤ ediam (fm T b (sh T a ω) '' closedBall 0 1)}.Finite) :
    S07.NestedNullTree (Cl T ω) := by
  have hnest : ∀ v j, Cl T ω (v ++ [j]) ⊆ Cl T ω v := by
    intro v j
    by_cases hv : Pr T (v ++ [j]) ω
    · obtain ⟨h1, h2⟩ := (Pr_append _ _ _).1 hv
      rw [Cl_pos hv, Cl_pos h1, fm_append, image_comp]
      exact image_mono (fm_chart (h.sh v) h2).closed.image_subset
    · rw [Cl, ite_eq_right hv]; exact empty_subset _
  refine ⟨hnest, fun v ε hε => ?_, fun ray => ?_⟩
  · by_cases hv : Pr T v ω
    · obtain ⟨δ, hδ, hd⟩ := small_image (fm_chart h hv).cont hε
      refine (step_large (h v) δ hδ).subset fun j hj => ?_
      have h1 := Cl_large hε hj
      have h2 := ((Pr_append _ _ _).1 h1).2
      have hC := map_chart (h v) h2.1
      have h3 : ENNReal.ofReal ε ≤ ediam (Cl T ω (v ++ [j])) := hj
      rw [Cl_pos h1, fm_append, image_comp] at h3
      have h4 := hd _ (fm_chart (h.sh v) h2).closed.image_subset h3
      refine ⟨h2.1, ?_⟩
      have hb : Bornology.IsBounded (T.map (sh T v ω) j '' closedBall 0 1) :=
        isBounded_closedBall.subset hC.closed.image_subset
      have h5 : ENNReal.ofReal δ ≤ ediam (T.map (sh T v ω) j '' closedBall 0 1) := h4
      exact (ENNReal.ofReal_le_iff_le_toReal hb.ediam_ne_top).1 h5
    · refine (Set.finite_empty).subset fun j hj => ?_
      exact hv ((Pr_append _ _ _).1 (Cl_large hε hj)).1
  · change Tendsto (fun n => ediam (Cl T ω (P157.pre ray n))) atTop (𝓝 0)
    have hanti : Antitone fun n => Cl T ω (P157.pre ray n) :=
      antitone_nat_of_succ_le fun n => by rw [P157.pre_succ]; exact hnest _ _
    rw [ENNReal.tendsto_nhds_zero]
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, hf⟩ := hcon
    obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
    have hbig : ∀ n, ENNReal.ofReal x ≤ ediam (Cl T ω (P157.pre ray n)) := fun n => by
      obtain ⟨m, hm, h1⟩ := (hf.forall_exists_of_atTop n)
      rw [ENNReal.ofReal_coe_nnreal]
      exact hx.le.trans (h1.le.trans (ediam_mono (hanti hm)))
    have hP : ∀ n, Pr T (P157.pre ray n) ω := fun n => Cl_large hx' (hbig n)
    have hinj : ∀ r : ℕ → ℕ, Function.Injective (P157.pre r) := fun r a b e => by
      rw [← P157.pre_length r a, e, P157.pre_length]
    by_cases hfin : ∃ N, ∀ n ≥ N, ¬ PosAt T (sh T (P157.pre ray n) ω) (ray n)
    · obtain ⟨N, hN'⟩ := hfin
      obtain ⟨δ, hδ, hd⟩ := small_image (fm_chart h (hP N)).cont hx'
      refine (hN (P157.pre ray N) δ hδ).not_infinite ((infinite_range_of_injective (hinj fun i => ray (N + i))).mono ?_)
      rintro _ ⟨n, rfl⟩
      have h1 := hbig (N + n)
      rw [Cl_pos (hP _), P157.pre_add, fm_append, image_comp] at h1
      have h2 := hP (N + n)
      rw [P157.pre_add, Pr_append] at h2
      refine ⟨?_, hd _ (fm_chart (h.sh _) h2.2).closed.image_subset h1⟩
      clear h1 h2
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [P157.pre_succ, Ng_append]
        refine ⟨ih, ?_, trivial⟩
        have h3 := hP (N + n + 1)
        rw [P157.pre_succ, Pr_append] at h3
        have h4 := hN' (N + n) (Nat.le_add_right _ _)
        rw [P157.pre_add, sh_append] at h3 h4
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h3.2.1
        exact ⟨c, hc, by_contra fun h5 => h4 ⟨c, hc, by simpa using h5⟩⟩
    · push Not at hfin
      refine (positive_finite h hx').not_infinite (Set.infinite_of_not_bddAbove ?_ |>.image (f := fun n => P157.pre ray (n + 1))
        (s := {n | PosAt T (sh T (P157.pre ray n) ω) (ray n)}) ((hinj ray).comp Nat.succ_injective).injOn |>.mono ?_)
      · rintro ⟨N, hN'⟩
        obtain ⟨n, hn, h1⟩ := hfin (N + 1)
        have := hN' h1
        omega
      · rintro _ ⟨n, hn, rfl⟩
        have h1 := hbig (n + 1)
        rw [Cl_pos (hP _)] at h1
        exact ⟨_, _, P157.pre_succ ray n, hP _, hn, h1⟩

/-- **All cells of a late generation are small.** -/
theorem mesh_core (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (h9 : S06.L4_9) (hw : S06.U4_7_whole)
    (hT : IsDiskTree T) (hP : ∀ᵐ ω ∂T.law, ProxyStep (T.step ω)) :
    ∀ᵐ ω ∂T.law, ∀ ε > 0, ∃ d, ∀ K ∈ cells T d ω, Metric.diam K < ε := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  obtain ⟨p, hp, hn, -⟩ := P157.exists_power
  obtain ⟨γ₀, hγ₀, C, -, H, mH, hH⟩ := hw (p / xi0) (div_pos hp hx)
  obtain ⟨a1, a2⟩ := hH 2 ⟨hγ₀.2, le_rfl⟩ 1 one_pos
  have i1 : IsProbabilityMeasure T.law := hT.1
  have mD : Measurable fun ω => (T.disk ω).1 := measurable_fst.comp hT.2.1
  have eD : T.law.map (fun ω => (T.disk ω).1) = S05.K 2 1 := by
    have e : T.law.map (fun ω => (T.disk ω).1) = (T.law.map T.disk).map Prod.fst := (Measure.map_map measurable_fst hT.2.1).symm
    rw [e, hT.2.2.2.2.2.1, unitLaw, Measure.map_fst_prod, measure_univ, one_smul]
  have b1 : ∀ᵐ ω ∂T.law, ImageBound 2 (T.disk ω).1.1.1 boundaryCircle (H 2 (T.disk ω).1.1) := by
    have := fst_K.ae a1
    rw [← eD] at this
    exact ae_of_ae_map mD.aemeasurable this
  have b2 : ∀ᵐ ω ∂T.law, InteriorMetric (points dWin) (px T ω) ∧
      ∀ n : ℕ, 0 < lowerCost (points dWin) (px T ω) (1 / ((n : ℝ) + 1) / 2) := by
    have := ae_all_iff.2 fun n : ℕ => P157.root_low h1 h2 h9 one_pos (ε := 1 / ((n : ℝ) + 1) / 2) (by positivity)
    rw [← eD] at this
    filter_upwards [ae_of_ae_map mD.aemeasurable this] with ω hω
    exact ⟨(hω 0).1, fun n => (hω n).2⟩
  have b3 : ∀ᵐ ω ∂T.law, ∀ n, 0 < S07.jumpSize (T.path ω) n → ∀ q : InteriorPath (points dWin),
      length (unitProxy 2 (S08.scaleDisk (S07.jumpSize (T.path ω) n ^ 2) (T.disk (T.shift n ω)).1.1).1) q.1 0 1 ≤
        ENNReal.ofReal (S07.jumpSize (T.path ω) n ^ xi0) * length (px T (T.shift n ω)) q.1 0 1 := by
    refine ae_all_iff.2 fun n => ?_
    have mn : Measurable fun ω => (T.disk (T.shift n ω)).1 := mD.comp (hT.2.2.2.1 n)
    have en : T.law.map (fun ω => (T.disk (T.shift n ω)).1) = S05.K 2 1 := by
      have := (Measure.map_map mD (hT.2.2.2.1 n) (μ := T.law)).symm
      rw [shift_law hT n, eD] at this
      exact this
    exact scale_ae h1 h2 mn en (measurable_per hT n)
  have mg : Measurable fun ω => H 2 (T.disk ω).1.1 ^ (p / xi0) := ((mH 2).comp (measurable_fst.comp mD)).pow_const _
  have hg : ∫⁻ ω, H 2 (T.disk ω).1.1 ^ (p / xi0) ∂T.law ≠ ⊤ := by
    have m1 : Measurable fun x : S05.D => H 2 x.1 ^ (p / xi0) := ((mH 2).comp measurable_fst).pow_const _
    have m2 : Measurable fun x : DiskState => H 2 x ^ (p / xi0) := (mH 2).pow_const _
    have e1 := lintegral_map (μ := T.law) m1 mD
    rw [eD] at e1
    have e2 := lintegral_map (μ := S05.K 2 1) m2 measurable_fst
    rw [show (S05.K 2 1).map Prod.fst = diskLaw 2 1 from (P131.data_of h1 h2 (Or.inr rfl) one_pos).root_fst] at e2
    rw [← e1, ← e2]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top a2
  have b4 := finite_Ph hT mg hg hn
  have b5 : ∀ᵐ ω ∂T.law, Nice T (H 2) ω := by
    filter_upwards [hT.2.2.2.2.2.2.2, hP, b3, b1] with ω c1 c2 c3 c4
    exact ⟨c1, c2, c3, c4⟩
  filter_upwards [ae_sh hT b5, ae_sh hT b2, ae_sh hT b4] with ω c1 c2 c3 ε hε
  have hF : Fine T ω := fun a => (c1 a).geo
  have hnull := nested_null hF fun a ε hε => negative_finite (fun b => by rw [← sh_append]; exact c1 _) hp
    (c2 a).1 (c2 a).2 (c3 a) hε
  obtain ⟨N, hN⟩ := ((P140.NullTree_finite_of _ hnull ε hε).image List.length).bddAbove
  refine ⟨N + 1, fun K hK => ?_⟩
  obtain ⟨a, ha, h3, rfl⟩ := mem_cells hK
  by_contra hd
  have hb : Bornology.IsBounded (fm T a ω '' closedBall 0 1) :=
    isBounded_closedBall.subset (fm_chart hF h3).closed.image_subset
  have : a.length ≤ N := hN ⟨a, by
    change ENNReal.ofReal ε ≤ ediam (Cl T ω a)
    rw [Cl_pos h3]
    exact (ENNReal.ofReal_le_iff_le_toReal hb.ediam_ne_top).2 (not_lt.1 hd), rfl⟩
  omega

end CriticalFK.P485

#print axioms CriticalFK.P485.mesh_core
