import CriticalFK.P348Cell
import CriticalFK.P348Geo

/-! P348: the first scale around a place z: the fields of the big disk give the initial state and, independently, a sample of the chain. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- The data of one place: its split at unit scale, and the indices of the codes around it. -/
structure Cl (e : Env) where
  Rb : ℝ
  z : ℂ
  M : ℕ
  k0 : ℕ
  kk : ℕ → ℤ × ℤ
  M₀ : ℝ → ℝ≥0∞
  w : Fld (Dk Rb) → Fld (Dk Rb)
  i : Fld (Dk Rb) → Fld (Dk e.ϱ)
  Y : Fld (Dk Rb) → ℝ
  hk0 : 0 < k0
  hM : e.m = M
  sub : ‖z‖ + e.ϱ ≤ Rb
  patch : Patch Rb e.ϱ e.κ z 1 M₀ w i Y

/-- Fields of the big disk and seeds of all codes. -/
abbrev Om (Rb : ℝ) := (Fld (Dk Rb) × Fld (Dk Rb)) × (GridCode → ℕ → ℝ)
def omLaw (Rb : ℝ) : Measure (Om Rb) := ((S01.diskLaw 0 Rb).prod (S01.diskLaw 0 Rb)).prod shellSeedLaw

instance : IsProbabilityMeasure shellSeedLaw := by unfold shellSeedLaw; infer_instance

namespace Cl
variable {e : Env} (c : Cl e)

theorem hRb : 0 < c.Rb := by linarith [c.sub, norm_nonneg c.z, e.hϱ]
theorem hM2 : 2 ≤ c.M := by
  have h := e.hm; rw [c.hM] at h
  have : (2 : ℝ) ≤ c.M := by linarith
  exact_mod_cast this

theorem prob : IsProbabilityMeasure (omLaw c.Rb) := by
  have := P53.disk_probability 0 c.hRb
  unfold omLaw; infer_instance

theorem confj (j : ℕ) : MoT.Conf (aff c.z (rr c.M j)) e.D (Dk c.Rb) := by
  have h0 := rr_pos c.hM2 j
  refine conf_to h0 fun y hy => mem_Dk.2 ?_
  have h1 : dist y c.z < rr c.M j * e.ϱ := hy
  have h2 : rr c.M j ≤ 1 := by rw [← rr_zero c.M]; exact rr_anti c.hM2 (Nat.zero_le j)
  rw [dist_eq_norm] at h1
  have h3 : ‖y‖ ≤ ‖y - c.z‖ + ‖c.z‖ := by simpa using norm_add_le (y - c.z) c.z
  have h4 : rr c.M j * e.ϱ ≤ e.ϱ := by nlinarith [e.hϱ]
  linarith [c.sub]

theorem conf1 : MoT.Conf (aff c.z 1) e.D (Dk c.Rb) := by have := c.confj 0; rwa [rr_zero] at this

/-- The value at the centre of the first coarse part. -/
def a₀ (k : Fld (Dk c.Rb)) : ℝ := quantumCircle (MoT.S03F1.comp e.D (aff c.z 1) k) 0 1

theorem measurable_a₀ : Measurable c.a₀ := (P40.measurable_circle _ _ _).comp (MoT.S03F1.measurable_comp c.conf1)

/-- The initial state. -/
def q0 (p : Fld (Dk c.Rb) × Fld (Dk c.Rb)) : e.Q :=
  (⟨-c.a₀ (c.w p.1), 2 * c.Y (c.w p.1) + 2 * c.Y (c.w p.2), 0, 0, False⟩,
    (MoT.S03F1.comp e.D (aff c.z 1) (c.w p.1), MoT.S03F1.comp e.D (aff c.z 1) (c.w p.2)))

/-- The seeds along the codes. -/
def sd (ω : GridCode → ℕ → ℝ) (j : ℕ) : Seeds := fun l => ω (cd c.k0 j (c.kk j) l)

/-- The sample of the chain. -/
def X (s : Om c.Rb) : e.Sp := ((c.i s.1.1, c.i s.1.2), c.sd s.2)

theorem measurable_q0 : Measurable c.q0 := by
  have m1 : Measurable fun p : Fld (Dk c.Rb) × Fld (Dk c.Rb) => c.w p.1 := c.patch.mw.comp measurable_fst
  have m2 : Measurable fun p : Fld (Dk c.Rb) × Fld (Dk c.Rb) => c.w p.2 := c.patch.mw.comp measurable_snd
  have mc := MoT.S03F1.measurable_comp c.conf1
  refine Measurable.prodMk (St.measurable_mk ?_ ?_ measurable_const measurable_const measurable_const) ((mc.comp m1).prodMk (mc.comp m2))
  · exact (c.measurable_a₀.comp m1).neg
  · exact ((c.patch.mY.comp m1).const_mul 2).add ((c.patch.mY.comp m2).const_mul 2)

theorem measurable_sd : Measurable c.sd :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem law_sd : shellSeedLaw.map c.sd = Measure.infinitePi fun _ : ℕ => seedLaw := by
  have h1 := infinitePi_reindex (ι := GridCode) (κ := ℕ × ℤ) slotLaw (e := fun p => cd c.k0 p.1 (c.kk p.1) p.2) fun p q h => by
    obtain ⟨h1, -, h2⟩ := cd_inj c.hk0 h; exact Prod.ext h1 h2
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := ℤ) (X := ℕ → ℝ) (fun _ _ => slotLaw)
  have h3 : Measurable fun (ω : GridCode → ℕ → ℝ) (p : ℕ × ℤ) => ω (cd c.k0 p.1 (c.kk p.1) p.2) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  rw [← h1, Measure.map_map (MeasurableEquiv.measurable _) h3] at h2
  exact h2

theorem measurable_X : Measurable c.X :=
  ((c.patch.mi.comp (measurable_fst.comp measurable_fst)).prodMk (c.patch.mi.comp (measurable_snd.comp measurable_fst))).prodMk
    (c.measurable_sd.comp measurable_snd)

/-- The law of the initial state. -/
def ini : Measure e.Q := ((S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb)).map c.q0

theorem prob_ini : IsProbabilityMeasure c.ini := by
  have := P53.disk_probability 0 c.hRb
  exact (Measure.isProbabilityMeasure_map_iff c.measurable_q0.aemeasurable).2 inferInstance

/-- **The initial state is independent of the sample of the chain.** -/
theorem law_q0X : (omLaw c.Rb).map (fun s => (c.q0 s.1, c.X s)) = c.ini.prod e.spLaw := by
  have hP := P53.disk_probability 0 c.hRb
  have hQ := P53.disk_probability 0 e.hϱ
  have mw := c.patch.mw; have mi := c.patch.mi
  have hw : IsProbabilityMeasure ((S01.diskLaw 0 c.Rb).map c.w) :=
    (Measure.isProbabilityMeasure_map_iff mw.aemeasurable).2 inferInstance
  let F : Fld (Dk c.Rb) × Fld (Dk c.Rb) → Fld (Dk c.Rb) × Fld (Dk c.Rb) := fun p => (c.w p.1, c.w p.2)
  let I : Fld (Dk c.Rb) × Fld (Dk c.Rb) → Fld e.D × Fld e.D := fun p => (c.i p.1, c.i p.2)
  have mF : Measurable F := (mw.comp measurable_fst).prodMk (mw.comp measurable_snd)
  have mI : Measurable I := (mi.comp measurable_fst).prodMk (mi.comp measurable_snd)
  have h1 : ((S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb)).map (fun p => (F p, I p)) =
      (((S01.diskLaw 0 c.Rb).map c.w).prod ((S01.diskLaw 0 c.Rb).map c.w)).prod ((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)) :=
    split_prod mw mi mw mi c.patch.law c.patch.law
  let q1 : Fld (Dk c.Rb) × Fld (Dk c.Rb) → e.Q := fun k =>
    (⟨-c.a₀ k.1, 2 * c.Y k.1 + 2 * c.Y k.2, 0, 0, False⟩, (MoT.S03F1.comp e.D (aff c.z 1) k.1, MoT.S03F1.comp e.D (aff c.z 1) k.2))
  have mq1 : Measurable q1 := by
    have mc := MoT.S03F1.measurable_comp c.conf1
    refine Measurable.prodMk (St.measurable_mk ?_ ?_ measurable_const measurable_const measurable_const)
      ((mc.comp measurable_fst).prodMk (mc.comp measurable_snd))
    · exact (c.measurable_a₀.comp measurable_fst).neg
    · exact ((c.patch.mY.comp measurable_fst).const_mul 2).add ((c.patch.mY.comp measurable_snd).const_mul 2)
  have e1 : c.q0 = q1 ∘ F := rfl
  have h2 : ((S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb)).map (fun p => (c.q0 p, I p)) = c.ini.prod ((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)) := by
    have h3 : ((S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb)).map F = ((S01.diskLaw 0 c.Rb).map c.w).prod ((S01.diskLaw 0 c.Rb).map c.w) :=
      (Measure.map_prod_map _ _ mw mw).symm
    have hq1 : IsProbabilityMeasure ((((S01.diskLaw 0 c.Rb).map c.w).prod ((S01.diskLaw 0 c.Rb).map c.w)).map q1) :=
      (Measure.isProbabilityMeasure_map_iff mq1.aemeasurable).2 inferInstance
    have h4 : c.ini = (((S01.diskLaw 0 c.Rb).map c.w).prod ((S01.diskLaw 0 c.Rb).map c.w)).map q1 := by
      rw [← h3, Measure.map_map mq1 mF]; rfl
    have h5 := congrArg (Measure.map (Prod.map q1 id)) h1
    rw [Measure.map_map (mq1.prodMap measurable_id) (mF.prodMk mI), ← Measure.map_prod_map _ _ mq1 measurable_id, Measure.map_id, ← h4] at h5
    exact h5
  have hi := c.prob_ini
  have h6 := Measure.map_prod_map ((S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb)) shellSeedLaw (c.measurable_q0.prodMk mI) c.measurable_sd
  rw [h2, law_sd] at h6
  have h7 := congrArg (Measure.map (MeasurableEquiv.prodAssoc)) h6
  rw [Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.measurable _) ((c.measurable_q0.prodMk mI).prodMap c.measurable_sd)] at h7
  exact h7.symm

theorem mp_X : MeasurePreserving c.X (omLaw c.Rb) e.spLaw := by
  have := c.prob_ini
  refine ⟨c.measurable_X, ?_⟩
  have h := congrArg (Measure.map Prod.snd) c.law_q0X
  have m : Measurable fun s : Om c.Rb => (c.q0 s.1, c.X s) := (c.measurable_q0.comp measurable_fst).prodMk c.measurable_X
  rw [Measure.map_map measurable_snd m, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

theorem mp_tl : MeasurePreserving e.tl e.spLaw e.spLaw := by
  refine ⟨e.measurable_tl, ?_⟩
  have h := congrArg (Measure.map Prod.snd) e.split_sp
  rw [Measure.map_map measurable_snd (e.measurable_hd.prodMk e.measurable_tl), Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

theorem mp_hd : MeasurePreserving e.hd e.spLaw e.nu := by
  refine ⟨e.measurable_hd, ?_⟩
  have h := congrArg (Measure.map Prod.fst) e.split_sp
  rw [Measure.map_map measurable_fst (e.measurable_hd.prodMk e.measurable_tl), Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- The sample seen from scale j on. -/
def Xj (j : ℕ) (s : Om c.Rb) : e.Sp := e.tl^[j] (c.X s)

theorem mp_Xj (j : ℕ) : MeasurePreserving (c.Xj j) (omLaw c.Rb) e.spLaw := (mp_tl.iterate j).comp c.mp_X

theorem zz_eq (j : ℕ) (s : Om c.Rb) : e.zz (c.X s) j = e.hd (c.Xj j s) := rfl

end Cl
end CriticalFK.P348
