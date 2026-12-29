import CriticalFK.P1279Soft
import CriticalFK.P1205Side
import CriticalFK.P1207Half
import CriticalFK.P1167Palm

/-! P1279: what is seen in the ball `fieldBall n` of a sample with one counted wall: the local
field modulo the period, the walls in the ball, the counted wall. The normalized lift is read
from it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205

/-- Local field, walls in the ball, counted wall. -/
abbrev View (n : ℕ) := (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) × S10.Wall

/-- The walls in the ball. -/
def seen (n : ℕ) : Set S10.Wall := {W | W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)}

theorem measurableSet_seen (n : ℕ) : MeasurableSet (seen n) :=
  measurableSet_wallTrace_subset_open (isOpen_disk _)

theorem seen_mono : Monotone seen := fun n m h W hW => hW.trans (image_mono (Metric.ball_subset_ball
  (by have : (n : ℝ) ≤ m := by exact_mod_cast h
      linarith)))

/-- The lift in the ball normalized at the counted wall. -/
def vL (n : ℕ) (z : View n) : Fld (fieldBall n) := normal (fieldBall n) z.2 z.1.1.rep

theorem measurable_vL (n : ℕ) : Measurable (vL n) := by
  have h : Measurable fun z : View n => (z.2, z.1.1.rep) :=
    measurable_snd.prodMk ((Lib.N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst.fst)
  intro E hE
  have h1 : MeasurableSet {p : S10.Wall × Fld (fieldBall n) | normal (fieldBall n) p.1 p.2 ∈ E} :=
    measurable_normal (fieldBall n) hE
  exact h h1

/-- The first layer of the counted wall, if its bounded side lies in the ball. -/
def vLay (n : ℕ) (z : View n) : Layer :=
  P202.firstLayer (fieldBall n) (inner z.2, innerDatum z.2, vL n z)

theorem measurable_vLay (hF : S43.U6_1a) (n : ℕ) : Measurable (vLay n) :=
  (P202.measurable_firstLayer hF.1 (fieldBall n)).comp
    ((measurable_inner.comp measurable_snd).prodMk
      ((measurable_innerDatum.comp measurable_snd).prodMk (measurable_vL n)))

/-! ### Tests in a smaller window -/

section Restrict
variable {U V : Window} (χ : ℕ → Window → PlaneTest)

theorem cutT_asTest (hVU : V ≤ U) (φ : Test V) (f : PlaneTest) :
    cutT (asTest U φ) f = asTest U (cutT φ f) := by
  have h1 : tsupport φ ⊆ points U := φ.tsupport_subset.trans hVU
  refine TestFunction.ext fun z => ?_
  rw [cutT_apply, Lib.N2_3.coe_asTest φ h1, Lib.N2_3.coe_asTest (cutT φ f)
    ((cutT φ f).tsupport_subset.trans hVU), cutT_apply]

theorem cut_restrict (hVU : V ≤ U) (φ : Test V) (h : Fld U) (f : PlaneTest) :
    restrictField V h (cutT φ f) = h (cutT (asTest U φ) f) := by
  rw [Lib.N2_3R.restrictField_apply hVU, cutT_asTest hVU]

theorem inn_restrict (hVU : V ≤ U) (D : Window) (φ : Test V) (h : Fld U) :
    inn χ D φ (restrictField V h) = inn χ D (asTest U φ) h := by
  unfold inn
  congr 1
  funext k
  exact cut_restrict hVU φ h _

theorem ext_restrict (hVU : V ≤ U) (D : Window) (φ : Test V) (h : Fld U) :
    restrictField V h φ - inn χ D φ (restrictField V h) =
      h (asTest U φ) - inn χ D (asTest U φ) h := by
  rw [inn_restrict χ hVU, Lib.N2_3R.restrictField_apply hVU]

end Restrict

section Meas
variable {X : Type} [MeasurableSpace X] {U : Window}

theorem measurable_cutoffU {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {O : X → Window}
    (hO : Measurable O) {L : X → Fld U} (hL : Measurable L) (φ : Test U) (k : ℕ) :
    Measurable fun x => L x (cutT φ (χ k (O x))) := by
  intro E hE
  have he : (fun x => L x (cutT φ (χ k (O x)))) ⁻¹' E =
      ⋃ f ∈ range (χ k), (O ⁻¹' {D | χ k D = f}) ∩ {x | L x (cutT φ f) ∈ E} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_range]
    constructor
    · exact fun h => ⟨_, ⟨O x, rfl⟩, rfl, h⟩
    · rintro ⟨f, -, h1, h2⟩
      rwa [h1]
  rw [he]
  exact MeasurableSet.biUnion (hχ.countable k) fun f _ => (hO (hχ.measurable k f)).inter
    (((LQGMetric.measurable_distOn_apply _).comp hL) hE)

theorem measurable_innU {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) {O : X → Window}
    (hO : Measurable O) {L : X → Fld U} (hL : Measurable L) (φ : Test U) :
    Measurable fun x => inn χ (O x) φ (L x) :=
  measurable_limUnder fun k => measurable_cutoffU hχ hO hL φ k

end Meas

/-! ### The walls outside, for arbitrary measures -/

/-- The measure of the walls inside a random window is a Borel function, without finiteness. -/
theorem measurable_insideMass {E : Set S10.Wall} (hE : MeasurableSet E) :
    Measurable fun q : S10.Wall × Measure S10.Wall =>
      q.2 (E ∩ {Y | Y.loop.trace ⊆ onSphere (inner q.1)}) := by
  let A (s : Finset ℕ) (V : S10.Wall) : Set S10.Wall :=
    if ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner V) then
      E ∩ {Y | Y.loop.trace ⊆ onSphere (un s)} else ∅
  have he (q : S10.Wall × Measure S10.Wall) :
      q.2 (E ∩ {Y | Y.loop.trace ⊆ onSphere (inner q.1)}) = ⨆ s, q.2 (A s q.1) := by
    have hU : E ∩ {Y : S10.Wall | Y.loop.trace ⊆ onSphere (inner q.1)} = ⋃ s, A s q.1 := by
      ext Y
      rw [mem_iUnion]
      constructor
      · rintro ⟨h1, h4⟩
        obtain ⟨s, h2, h3⟩ := (trace_sub_iff _ _).1 h4
        exact ⟨s, show Y ∈ A s q.1 from by simp only [A, ite_eq_left h2]; exact ⟨h1, h3⟩⟩
      · rintro ⟨s, hs⟩
        simp only [A] at hs
        split_ifs at hs with h2
        · exact ⟨hs.1, (trace_sub_iff _ _).2 ⟨s, h2, hs.2⟩⟩
        · exact hs.elim
    rw [hU]
    refine Directed.measure_iUnion fun s t => ?_
    by_cases h1 : ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner q.1)
    · by_cases h2 : ∀ i ∈ t, (P201.bl i : Set ℂ) ⊆ points (inner q.1)
      · have h3 : ∀ i ∈ s ∪ t, (P201.bl i : Set ℂ) ⊆ points (inner q.1) := fun i hi =>
          (Finset.mem_union.1 hi).elim (h1 i) (h2 i)
        have hm {a b : Finset ℕ} (hab : a ⊆ b) :
            E ∩ {Y : S10.Wall | Y.loop.trace ⊆ onSphere (un a)} ⊆
              E ∩ {Y | Y.loop.trace ⊆ onSphere (un b)} := fun Y hY =>
          ⟨hY.1, hY.2.trans (image_mono (biUnion_subset_biUnion_left hab))⟩
        refine ⟨s ∪ t, ?_, ?_⟩ <;> simp only [A, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
        · exact hm Finset.subset_union_left
        · exact hm Finset.subset_union_right
      · exact ⟨s, subset_rfl, by simp only [A, ite_eq_right h2]; exact empty_subset _⟩
    · exact ⟨t, by simp only [A, ite_eq_right h1]; exact empty_subset _, subset_rfl⟩
  simp only [he]
  refine Measurable.iSup fun s => ?_
  have hc : MeasurableSet {q : S10.Wall × Measure S10.Wall |
      ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner q.1)} := by
    have : {q : S10.Wall × Measure S10.Wall |
        ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner q.1)} =
        ⋂ i ∈ s, {q | (P201.bl i : Set ℂ) ⊆ points (inner q.1)} := by ext q; simp
    rw [this]
    exact Finset.measurableSet_biInter s fun i _ =>
      (measurable_inner.comp measurable_fst) (P201.meas_sub (P201.bl i).isOpen)
  have h1 : Measurable fun q : S10.Wall × Measure S10.Wall =>
      if ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner q.1) then
        q.2 (E ∩ {Y | Y.loop.trace ⊆ onSphere (un s)}) else 0 :=
    Measurable.ite hc ((Measure.measurable_coe (hE.inter (P209.measurableSet_inside (un s)))).comp
      measurable_snd) measurable_const
  convert h1 using 1
  funext q
  by_cases h : ∀ i ∈ s, (P201.bl i : Set ℂ) ⊆ points (inner q.1)
  · simp only [A, ite_eq_left h]
  · simp only [A, ite_eq_right h, measure_empty]

/-- The walls outside, shell by shell; shells of infinite mass are dropped. -/
def tame (q : S10.Wall × Measure S10.Wall) : Measure S10.Wall :=
  Measure.sum fun m => if q.2 (shell m) < ∞ then outside q.1 (q.2.restrict (shell m)) else 0

theorem measurable_tame : Measurable tame := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [tame, Measure.sum_apply _ hE]
  refine Measurable.tsum fun m => ?_
  have hS := measurableSet_shell m
  have hEm := hE.inter hS
  have hf : Measurable fun q : S10.Wall × Measure S10.Wall => q.2 (shell m) :=
    (Measure.measurable_coe hS).comp measurable_snd
  have h1 : Measurable fun q : S10.Wall × Measure S10.Wall =>
      if q.2 (shell m) < ∞ then q.2 (E ∩ shell m) -
        q.2 (E ∩ shell m ∩ {Y | Y.loop.trace ⊆ onSphere (inner q.1)}) else 0 :=
    Measurable.ite (measurableSet_lt hf measurable_const)
      (((Measure.measurable_coe hEm).comp measurable_snd).sub (measurable_insideMass hEm))
      measurable_const
  convert h1 using 1
  funext q
  by_cases h : q.2 (shell m) < ∞
  · have hi := P209.measurableSet_inside (inner q.1)
    simp only [ite_eq_left h]
    rw [outside, Measure.restrict_apply hE, Measure.restrict_apply (hE.inter
      (measurableSet_out q.1)), ← measure_sdiff inter_subset_left
        (hEm.inter hi).nullMeasurableSet
        ((measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt h).ne]
    congr 1
    ext Y
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
    tauto
  · simp only [ite_eq_right h, Measure.coe_zero, Pi.zero_apply]

theorem tame_eq {p : Bool} {S : WallSystem} (hv : ValidSystem p S) (V : S10.Wall) (n : ℕ) :
    tame (V, (wallCounting S).restrict (seen n)) =
      (outside V (wallCounting S)).restrict (seen n) := by
  have hO := measurableSet_out V
  have hN := measurableSet_seen n
  have h1 (m : ℕ) : (wallCounting S).restrict (seen n) (shell m) < ∞ :=
    ((Measure.restrict_apply_le _ _).trans (measure_mono (disjointed_subset _ m))).trans_lt
      (P1085.wallCounting_large_finite hv m)
  have h2 : (outside V (wallCounting S)).restrict (seen n) (⋃ m, shell m)ᶜ = 0 := by
    refine le_antisymm (((Measure.restrict_apply_le _ _).trans
      (Measure.restrict_apply_le _ _)).trans
        (P1139.wallCounting_zero fun W hW h => ?_).le) zero_le
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (P1207.diameter_pos (hv.1 W hW).1)
    refine h ?_
    rw [show (⋃ m, shell m) = ⋃ m, P1085.largeWalls m from iUnion_disjointed]
    exact mem_iUnion.2 ⟨m, hm.le⟩
  have h3 (m : ℕ) : outside V (((wallCounting S).restrict (seen n)).restrict (shell m)) =
      ((outside V (wallCounting S)).restrict (seen n)).restrict (shell m) := by
    unfold outside
    rw [Measure.restrict_comm hO (t := shell m), Measure.restrict_comm hO (t := seen n)]
  simp only [tame, h1, ite_true, h3]
  rw [← Measure.restrict_iUnion (s := shell) (disjoint_disjointed P1085.largeWalls)
    measurableSet_shell]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h2)

/-! ### The record in the ball -/

/-- The exterior part of a test in the ball. -/
def vExt (χ : ℕ → Window → PlaneTest) (n : ℕ) (φ : Test (fieldBall n)) (z : View n) : ℝ :=
  vL n z φ - inn χ (inner z.2) φ (vL n z)

@[instance_reducible]
def vRec (χ : ℕ → Window → PlaneTest) (n : ℕ) : MeasurableSpace (View n) :=
  MeasurableSpace.comap Prod.snd inferInstance ⊔
  MeasurableSpace.comap (fun z : View n => tame (z.2, z.1.2)) inferInstance ⊔
  ⨆ φ : Test (fieldBall n), MeasurableSpace.comap (vExt χ n φ) inferInstance

@[instance_reducible]
def vRecL (χ : ℕ → Window → PlaneTest) (n : ℕ) : MeasurableSpace (View n) :=
  vRec χ n ⊔ MeasurableSpace.comap (vLay n) inferInstance

theorem vRec_le {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (n : ℕ) :
    vRec χ n ≤ (inferInstance : MeasurableSpace (View n)) :=
  sup_le (sup_le measurable_snd.comap_le (measurable_tame.comp
    (measurable_snd.prodMk measurable_fst.snd)).comap_le) (iSup_le fun φ =>
      (((LQGMetric.measurable_distOn_apply φ).comp (measurable_vL n)).sub
        (measurable_innU hχ (measurable_inner.comp measurable_snd) (measurable_vL n) φ)).comap_le)

theorem vRecL_le (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ) (n : ℕ) :
    vRecL χ n ≤ (inferInstance : MeasurableSpace (View n)) :=
  sup_le (vRec_le hχ n) (measurable_vLay hF n).comap_le

end CriticalFK.P1279
