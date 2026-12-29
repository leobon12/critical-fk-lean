import CriticalFK.P1167Inner
import CriticalFK.P206LiftLocal

/-! P1167: the joint character of the normalised field, read from the local field modulo the
period and from the wall, by a Borel function. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1167
open S10 P38 P203 P1084

abbrev LocalRecord (n : ℕ) := LocalAuxiliaryField (fieldBall n) × S10.Wall

instance (n : ℕ) : Fact (points (fieldBall n)).Nonempty := ⟨fieldBall_nonempty n⟩

/-- The bounded side has its datum in the representative raised by `k` periods. -/
def Reads (G : Set HField) (n : ℕ) (k : ℤ) (x : LocalRecord n) : Prop :=
  inner x.2 ≤ fieldBall n ∧ Level G (inner x.2) (innerDatum x.2 - k * commonPeriod)
    (restrictField (inner x.2) x.1.rep)

theorem measurableSet_reads {G : Set HField} (hG : MeasurableSet G) (n : ℕ) (k : ℤ) :
    MeasurableSet {x : LocalRecord n | Reads G n k x} := by
  have hm : Measurable fun x : LocalRecord n =>
      (inner x.2, innerDatum x.2 - k * commonPeriod, x.1.rep) :=
    (measurable_inner.comp measurable_snd).prodMk
      (((measurable_innerDatum.comp measurable_snd).sub_const _).prodMk
        ((Lib.N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst))
  exact hm (measurableLocal_level hG (fieldBall n))

def dec (m : ℕ) : ℤ := (Encodable.decode m).getD 0

theorem dec_encode (k : ℤ) : dec (Encodable.encode k) = k := by
  unfold dec; rw [Encodable.encodek]; rfl

theorem pick_ex (G : Set HField) (n : ℕ) (x : LocalRecord n) :
    ∃ m, Reads G n (dec m) x ∨ ∀ j, ¬ Reads G n (dec j) x := by
  by_cases h : ∃ m, Reads G n (dec m) x
  · exact h.imp fun m hm => Or.inl hm
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The number of periods. -/
def periods (G : Set HField) (n : ℕ) (x : LocalRecord n) : ℤ := dec (Nat.find (pick_ex G n x))

theorem measurable_periods {G : Set HField} (hG : MeasurableSet G) (n : ℕ) :
    Measurable (periods G n) := by
  refine (measurable_of_countable dec).comp (measurable_find (pick_ex G n) fun m =>
    (measurableSet_reads hG n _).union ?_)
  show MeasurableSet {x | ∀ j, ¬ Reads G n (dec j) x}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => (measurableSet_reads hG n _).compl

theorem periods_eq {G : Set HField} {n : ℕ} {x : LocalRecord n}
    (hB : S43.BoundedDisk (inner x.2)) {k : ℤ} (hk : Reads G n k x) : periods G n x = k := by
  have h : Reads G n (periods G n x) x :=
    (Nat.find_spec (pick_ex G n x)).resolve_right fun h =>
      h (Encodable.encode k) (by rw [dec_encode]; exact hk)
  have h1 := h.2.1.unique hB hk.2.1
  have h2 : ((periods G n x : ℤ) : ℝ) * commonPeriod = k * commonPeriod := by linarith
  exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' h2

def reader (G : Set HField) (n : ℕ) (φ ψ : PlaneTest) (x : LocalRecord n) : ℂ :=
  cis (x.1.rep (asTest (fieldBall n) φ) + x.1.rep (asTest (fieldBall n) ψ) +
    periods G n x * commonPeriod * (mass φ + mass ψ))

theorem measurable_reader {G : Set HField} (hG : MeasurableSet G) (n : ℕ) (φ ψ : PlaneTest) :
    Measurable (reader G n φ ψ) := by
  have h (χ : PlaneTest) : Measurable fun x : LocalRecord n => x.1.rep (asTest (fieldBall n) χ) :=
    (LQGMetric.measurable_distOn_apply _).comp
      ((Lib.N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst)
  have hk : Measurable fun x : LocalRecord n => ((periods G n x : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (measurable_periods hG n)
  exact Lib.N27_1Fin.cis_cont.measurable.comp
    (((h φ).add (h ψ)).add ((hk.mul_const _).mul_const _))

theorem norm_reader (G : Set HField) (n : ℕ) (φ ψ : PlaneTest) (x : LocalRecord n) :
    ‖reader G n φ ψ x‖ = 1 := Lib.N27_1Fin.norm_cis_one _

theorem mass_asTest {V : Window} {φ : PlaneTest} (hφ : tsupport φ ⊆ points V) :
    mass (asTest V φ) = mass φ := by
  unfold mass; rw [Lib.N2_3.coe_asTest φ hφ]

theorem asTest_asTest {U V : Window} {φ : PlaneTest} (hφ : tsupport φ ⊆ points V) :
    asTest U (asTest V φ) = asTest U φ := by
  rw [Lib.N2_3.coe_asTest φ hφ]

theorem restrict_eval {U V : Window} (hVU : V ≤ U) (h : Fld U) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points V) : restrictField V h (asTest V φ) = h (asTest U φ) := by
  rw [Lib.N2_3R.restrictField_apply hVU, asTest_asTest hφ]

/-- A lift of the local class differs from the representative by whole periods. -/
theorem lift_periods {n : ℕ} (j : LocalAuxiliaryField (fieldBall n)) {k : Fld (fieldBall n)}
    (hk : reduceField commonPeriod k = j) :
    ∃ m : ℤ, k = fieldHeightEquiv (fieldBall n) (m * commonPeriod) j.rep := by
  have h := (Lib.N21_2Fin.reduce_rep commonPeriod_pos j).trans hk.symm
  obtain ⟨m, hm⟩ := Lib.N21_2Fin.reduce_eq_iff.1 h
  exact ⟨m, hm⟩

theorem restrict_height {U V : Window} (h : V ≤ U) (d : ℝ) (k : Fld U) :
    restrictField V (fieldHeightEquiv U d k) = fieldHeightEquiv V d (restrictField V k) :=
  restrict_fieldHeightEquiv h k d

/-- **Disk.** If the cell of the wall has the height `b`, and `b` raised by `j` periods is the
datum, then the reader gives the character of the field raised by `j` periods. -/
theorem reader_disk {G : Set HField} {n R : ℕ} (hR : n ≤ R) {h : Fld (fieldBall R)} {W : S10.Wall}
    (hB : S43.BoundedDisk (inner W)) (hle : inner W ≤ fieldBall n) {b : ℝ}
    (hl : Level G (inner W) b (restrictField (inner W) h)) {j : ℤ}
    (hd : innerDatum W = b + j * commonPeriod) {φ ψ : PlaneTest}
    (hφ : tsupport φ ⊆ points (fieldBall n)) (hψ : tsupport ψ ⊆ points (fieldBall n)) :
    (∃ k, Reads G n k (reduceField commonPeriod (restrictField (fieldBall n) h), W)) ∧
    reader G n φ ψ (reduceField commonPeriod (restrictField (fieldBall n) h), W) =
      cis (h (asTest (fieldBall R) φ) + j * commonPeriod * mass φ +
        (h (asTest (fieldBall R) ψ) + j * commonPeriod * mass ψ)) := by
  set J := reduceField commonPeriod (restrictField (fieldBall n) h) with hJ
  obtain ⟨m, hm⟩ := lift_periods J hJ.symm
  have hv := fieldBall_mono hR
  have h1 : restrictField (inner W) h =
      fieldHeightEquiv (inner W) (m * commonPeriod) (restrictField (inner W) J.rep) := by
    rw [← restrict_height hle, ← hm, P202.restrict_restrict hv hle]
  have h2 : restrictField (inner W) J.rep =
      fieldHeightEquiv (inner W) (-(m * commonPeriod)) (restrictField (inner W) h) := by
    rw [h1, fieldHeightEquiv_add, neg_add_cancel]
    apply Lib.N25_2.fld_ext
    intro χ
    rw [fieldHeightEquiv_apply, zero_mul, add_zero]
  have hk : Reads G n (j + m) (J, W) := by
    refine ⟨hle, ?_⟩
    show Level G (inner W) (innerDatum W - ((j + m : ℤ) : ℝ) * commonPeriod)
      (restrictField (inner W) J.rep)
    rw [h2]
    convert hl.shift (-(m * commonPeriod)) using 1
    rw [hd]; push_cast; ring
  refine ⟨⟨_, hk⟩, ?_⟩
  unfold reader
  rw [periods_eq (x := (J, W)) hB hk]
  have e : ∀ {χ : PlaneTest}, tsupport χ ⊆ points (fieldBall n) →
      h (asTest (fieldBall R) χ) = J.rep (asTest (fieldBall n) χ) + m * commonPeriod * mass χ := by
    intro χ hχ
    rw [← restrict_eval hv h hχ, hm, fieldHeightEquiv_apply]
    congr 2
    exact mass_asTest hχ
  rw [e hφ, e hψ]
  congr 1
  push_cast; ring

/-- **Sphere.** At a wall whose bounded side is read, the reader gives the character of the
selected lift: its trace exists in the selected chart, and all charts read the same height. -/
theorem reader_sphere (hT : ThinTrace) {G : Set HField} (hG : ∀ k ∈ G, ThinBound k) {n : ℕ}
    {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace)
    {k : ℤ} (hk : Reads G n k (localField (fieldBall n) J, W)) {L : PlaneField}
    (hL : LiftAtWall J W L) {φ ψ : PlaneTest}
    (hφ : tsupport φ ⊆ points (fieldBall n)) (hψ : tsupport ψ ⊆ points (fieldBall n)) :
    reader G n φ ψ (localField (fieldBall n) J, W) = cis (L φ + L ψ) := by
  have hB := boundedDisk_inner hW hp
  set j := localField (fieldBall n) J with hj
  have hLj : reduceField commonPeriod (restrictField (fieldBall n) L) = j := by
    obtain ⟨a, ha⟩ := P205.lift_eq hL.1
    rw [ha, Lib.N21_2.restrict_shift le_top]
    exact (Quot.sound ⟨a, rfl⟩ : reduceField commonPeriod _ = reduceField commonPeriod _).symm
  obtain ⟨m, hm⟩ := lift_periods j hLj
  have hle : inner W ≤ fieldBall n := hk.1
  have h1 : restrictField (inner W) L =
      fieldHeightEquiv (inner W) (m * commonPeriod) (restrictField (inner W) j.rep) := by
    rw [← restrict_height hle, ← hm, P202.restrict_restrict le_top hle]
  have h2 := hk.2.shift (m * commonPeriod)
  change Level G (inner W) (innerDatum W - k * commonPeriod + m * commonPeriod) _ at h2
  rw [← h1] at h2
  obtain ⟨x, z, hz, -⟩ := (isConnected_onSphere hB).nonempty
  obtain ⟨q, hq⟩ := P202.denseRange_rationalPoint.exists_mem_open (inner W).isOpen ⟨z, hz⟩
  have hf := (P205.sideChart_spec hW (innerSide W)).1
  rw [← onSphere_inner hW] at hf
  obtain ⟨θ, χ, hχ, hne, ht⟩ := hT (inner W) hB _ hq _ hf L _ (hG _ (h2.2 q (boundedDisk_disky hB hq)))
  have h3 := tendsto_nhds_unique ht (hL.2 (innerSide W) θ χ hχ)
  have h4 : innerDatum W - k * commonPeriod + m * commonPeriod = innerDatum W :=
    mul_right_cancel₀ hne h3
  have hmk : m = k := by
    have : (m : ℝ) * commonPeriod = k * commonPeriod := by linarith
    exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' this
  subst hmk
  unfold reader
  rw [periods_eq (x := (j, W)) hB hk]
  have e : ∀ {χ : PlaneTest}, tsupport χ ⊆ points (fieldBall n) →
      L χ = j.rep (asTest (fieldBall n) χ) + m * commonPeriod * mass χ := by
    intro χ hχ
    have h5 := restrict_eval (le_top : fieldBall n ≤ ⊤) L hχ
    rw [Lib.N2_3.asTest_self (U := ⊤) χ, hm, fieldHeightEquiv_apply] at h5
    rw [← h5]
    congr 2
    exact mass_asTest hχ
  rw [e hφ, e hψ]
  congr 1
  ring

end CriticalFK.P1167
