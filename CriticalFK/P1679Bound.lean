import CriticalFK.P1645Defs
import CriticalFK.P964Law

/-! P1679: paths and sources at SEVERAL addresses of one side, read together from the code of the cut and the seeds of this side;
the finite bound and the convergence for this joint reading. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1679
open S48 I01 S03 ST1 P659 P1160

/-- Keys which are good for the paths and for the sources. -/
def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  P1160.GoodKeys k M t f ∧ P964.GoodKeys k M t f

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    have hu : ∀ (u : Seeds) (s : Bool) (hp), ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
      intro u s hp q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    refine ⟨H.keys, ⟨H.keys_injective, H.keys_central, ?_⟩, H.keys_injective, H.keys_central, ?_⟩
    · intro _ y hy u s hp a
      rcases y with ⟨N, marks⟩
      dsimp only at hy
      subst N
      refine (side_values (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) (hu u s hp) a).trans ?_
      have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
      unfold capVal
      rw [hJ]
      rfl
    · intro _ y hy u s hp a
      rcases y with ⟨N, marks⟩
      dsimp only at hy
      subst N
      refine (P964.side_tail (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) (hu u s hp) a).trans ?_
      have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
      unfold P964.codeT
      rw [ite_eq_left hp, hJ]
      rfl
  · obtain ⟨f, h1, h2, -⟩ := P659.goodKeys_exists hr k M t
    exact ⟨f, ⟨h1, h2, fun h => (ht h).elim⟩, h1, h2, fun h => (ht h).elim⟩

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

/-- The seeds of the two sides. -/
def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds := fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s, q))

/-- Code and seeds are independent. -/
theorem code_tapes_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, tapes hr x)) = (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent hr hP (tapes hr) (tapes_measurable hr) _ fun k y t => ?_
  have h := sign_groups_law (keys_good hr k y.1 t).1.1
  have h2 := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h2
  rw [← h2, Measure.map_map measurable_snd]
  · rfl
  · refine Measurable.prodMk ?_ ?_
    · exact coin_measurable.comp (measurable_pi_apply _)
    · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => measurable_pi_apply _

/-- What is seen at the addresses `as` of the side `s`, from code and seeds. -/
abbrev Rd (N : ℕ) := Fin N → P1160.Obs × P964.Tail

def side {N : ℕ} (s : Bool) (as : Fin N → List ℕ) (z : P191.CutCode × (Bool → Seeds)) : Rd N :=
  fun i => (codeVal (as i) (codeDisk z.1 s) (z.2 s), P964.codeT (as i) (codeDisk z.1 s) (z.2 s))

def obs {N : ℕ} (s : Bool) (as : Fin N → List ℕ) (x : PalmSample) : Rd N := side s as (readCode x, tapes P660.ring_law x)

theorem side_measurable {N : ℕ} (s : Bool) (as : Fin N → List ℕ) : Measurable (side s as) :=
  measurable_pi_iff.2 fun i => (pairVal_measurable s (as i)).prodMk (P964.pairT_measurable s (as i))

theorem obs_measurable {N : ℕ} (s : Bool) (as : Fin N → List ℕ) : Measurable (obs s as) :=
  (side_measurable s as).comp (readCode_measurable.prodMk (tapes_measurable _))

/-- **The finite bound** (the proof is the one of `P1160.exact_bound`). -/
theorem exact_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (N : ℕ) (as : Fin N → List ℕ) (V : Set (Rd N)),
    MeasurableSet V → exactPalmLaw n (unitScale n) {x | Window m (unitScale n) s (readCode x) ∧ obs s as x ∈ V} ≤
      K * pairLaw (unitScale n) {x | obs s as x ∈ V} := by
  obtain ⟨K, hK, h⟩ := code_bound hm
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, h', hB.eventually_ge_atTop 2] with n h1 h2 hB2 s N as V hV
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p1 : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP0
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
  set σ : Measure (Bool → Seeds) := Measure.pi fun _ : Bool => seedsLaw
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  have hκ : Measurable fun x : PalmSample => (readCode x, tapes hr x) := readCode_measurable.prodMk (tapes_measurable hr)
  let W : Set (P191.CutCode × (Bool → Seeds)) := {z | side s as z ∈ V}
  let W' : Set (P191.CutCode × (Bool → Seeds)) :=
    {z | z.1.2.2 ∈ volumeConstraint (n+1) z.1.1.1 z.1.1.2 ∧ Window m (B (n+1)) s z.1 ∧ side s as z ∈ V}
  have mW : MeasurableSet W := side_measurable s as hV
  have mW' : MeasurableSet W' := (measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2}))).inter
    ((measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m (B (n+1)) s c}))).inter mW)
  have e1 : pairLaw P {x | obs s as x ∈ V} = ((mixedCode P).prod σ) W := by
    rw [← code_tapes_law hr hP0, Measure.map_apply hκ mW]
    rfl
  have e2 : pairLaw P ({x | Window m P s (readCode x) ∧ obs s as x ∈ V} ∩ P594.sizeSet n) ≤ ((mixedCode P).prod σ) W' := by
    rw [← code_tapes_law hr hP0, Measure.map_apply hκ mW']
    refine measure_mono_ae ?_
    filter_upwards [P1161.code_volume P] with x hv
    rintro ⟨⟨h3, h4⟩, h5⟩
    have h5' : x.1 = n := h5
    rw [h5'] at hv
    exact ⟨hv, by rw [← hP]; exact h3, h4⟩
  have e3 : ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' ≤ K * ((mixedCode P).prod σ) W := by
    rw [Measure.prod_apply_symm mW', Measure.prod_apply_symm mW, ← lintegral_const_mul _ (measurable_measure_prodMk_right mW'),
      ← lintegral_const_mul _ (measurable_measure_prodMk_right mW)]
    exact lintegral_mono fun u => h1 P s {D | (fun i => (codeVal (as i) D (u s), P964.codeT (as i) D (u s)) : Rd N) ∈ V}
  have e4 : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' := mul_le_mul' e4 e2
    _ = C * (((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W') := mul_assoc _ _ _
    _ ≤ C * (K * ((mixedCode P).prod σ) W) := mul_le_mul_right e3 _
    _ = _ := by rw [e1, mul_assoc]

/-- The bound for the joint readings along a sequence of samples. -/
def Bound {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ m : ℝ, 1 < m → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ j in atTop, ∀ (s : Bool) (N : ℕ) (as : Fin N → List ℕ) (V : Set (Rd N)), MeasurableSet V →
    p.law.map (p.finite j) {x | Window m (p.scale j) s (readCode x) ∧ obs s as x ∈ V} ≤ K * pairLaw (p.scale j) {x | obs s as x ∈ V}

/-- Both kinds of extraction have the common properties and the bound. -/
theorem ext_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : P965.Extraction p) (hm : HasMosaicLimits p) : P964.Ext p ∧ Bound p := by
  rcases hp with hp | ⟨n, hp⟩
  · refine ⟨P964.ext_raw h1 h3 ⟨hp, hm⟩, fun m _ => ⟨1, ENNReal.one_ne_top, .of_forall fun j s N as V _ => ?_⟩⟩
    rw [(hp.2.1 j).2.2, one_mul]
    exact measure_mono fun x hx => hx.2
  · refine ⟨P964.ext_exact h1 h3 hp, fun m hm => ?_⟩
    obtain ⟨hn, hscale, hf, -⟩ := hp
    obtain ⟨K, hK, h⟩ := exact_bound hm
    refine ⟨K, hK, (hn.eventually h).mono fun j hj s N as V hV => ?_⟩
    rw [(hf j).2, hscale]
    exact hj s N as V hV

/-- Paths and sources at several addresses. -/
abbrev Vals (N : ℕ) := Fin N → S12.SidePath × ℝ

def num {N : ℕ} (P : ℝ) (r : Rd N) : Vals N := fun i => ((readPart P (r i).1).2.2.2, (r i).2.2.1)

theorem num_measurable {N : ℕ} (P : ℝ) : Measurable (num (N := N) P) :=
  measurable_pi_iff.2 fun i => ((Measurable.of_discrete (f := readPart P)).comp (measurable_pi_apply i).fst).snd.snd.snd.prodMk
    (measurable_pi_apply i).snd.snd.fst

/-- The limit values. -/
def lims {N : ℕ} (L : PrimaryLimit) (s : Bool) (as : Fin N → List ℕ) : Vals N :=
  fun i => (P1645.pathAt L (sideAddress s (as i)), L.sources (Encodable.encode (sideAddress s (as i))))

/-- **The joint readings converge.** -/
theorem num_tendsto {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop) (h : P964.Conv p ω)
    {N : ℕ} (s : Bool) (as : Fin N → List ℕ) :
    Tendsto (fun j => num (p.scale j) (obs s as (p.finite j ω))) atTop (𝓝 (lims (p.limit ω) s as)) := by
  have h3 := (read_tendsto hP h.weight h.node (h.good []).root s []).1 s
  have pos : ∀ᶠ j in atTop, 0 < (codeDisk (readCode (p.finite j ω)) s).1 := by
    filter_upwards [h3.eventually (lt_mem_nhds (h.good []).root), hP.eventually_gt_atTop 0] with j h4 h5
    exact_mod_cast (div_pos_iff_of_pos_right h5).1 h4
  refine tendsto_pi_nhds.2 fun i => ?_
  have a1 := (read_tendsto hP h.weight h.node (h.good []).root s (as i)).2.snd_nhds.snd_nhds.snd_nhds
  have a2 := (h.obs hP s (as i)).snd_nhds.fst_nhds
  refine (a1.prodMk_nhds a2).congr' ?_
  filter_upwards [pos] with j hj
  have ht := (weight_support (h.weight j)).1
  have K := keys_good P660.ring_law (p.finite j ω).1 (p.finite j ω).2.1.1.1 (p.finite j ω).2.2
  have e1 : P1160.obs P660.ring_law s (as i) (p.finite j ω) = (obs s as (p.finite j ω) i).1 := by
    refine (sideVal_eq _ s (as i) _ ht).symm.trans ?_
    change _ = codeVal (as i) _ _
    unfold sideVal codeVal
    rw [ite_eq_left hj, ite_eq_left hj]
    exact congrArg (Prod.mk _) (K.1.2.2 ht _ rfl _ s hj (as i))
  have e2 : P964.obs P660.ring_law s (as i) (p.finite j ω) = (obs s as (p.finite j ω) i).2 :=
    (P964.obs_eq _ s (as i) ht hj).trans (K.2.2.2 ht _ rfl _ s hj (as i))
  rw [e1, e2]
  rfl

end CriticalFK.P1679
