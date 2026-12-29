import CriticalFK.P223Length
import CriticalFK.P88Main

/-! P223: the boundary length of a caller, read on the sphere, is a local object. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04 MoT MoT.Anc P88 P91

/-- The disk on the half-plane. -/
def hfield (d : DiskState) : HField := chg 2 hWin Complex.log d.1

/-- What is used of one critical disk. -/
structure GoodDisk (d : DiskState) : Prop where
  len : (d.2.2 : Measure ℂ) = (halfLength 2 (hfield d)).map bd
  circle : ∃ s > 0, CircleLength d.2.2 s
  crit : CritGood {0}ᶜ (hfield d)

variable {q q₁ q₂ : QuantumChart} {D D₁ D₂ O U : Window}

theorem corr_two (f : ℂ → ℂ) (z : ℂ) : corr 2 f z = 2 * Real.log ‖deriv f z‖ := by
  have h2 : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  unfold corr; rw [h2]

theorem unit_eq (d : DiskState) : S05.unitField 2 d = chg 2 dWin uncayley (hfield d) := by
  unfold S05.unitField hfield
  rw [chg_comp 2 S06P9.conf_log conf_uncayley]; rfl

theorem hv_conf (_ : Fits q D) : Conf S04.cayley (hv q O) (offPole q) := by
  refine ⟨conf_cayley.diff.mono (hv_le q O), conf_cayley.inj.mono (hv_le q O), fun z hz => ?_⟩
  rw [points_hv] at hz
  rw [points_offPole, poles_closed]
  exact ⟨mem_D.2 (P88.cayley_lt hz.1), ne_pole hz.2⟩

theorem coord_cay_conf (h : Fits q D) : Conf (q.coord ∘ S04.cayley) (hv q O) O := by
  have h1 := h.coord_conf
  have h2 := hv_conf (O := O) h
  refine ⟨h1.diff.comp h2.diff h2.maps, fun z hz w hw e => h2.inj hz hw (h1.inj (h2.maps hz) (h2.maps hw) e), fun z hz => ?_⟩
  rw [points_hv] at hz
  exact (coord_eq hz.2).2

theorem field_read (h : Fits q D) (L : PlaneField) (hp : q.Pulls 2 L (S05.unitField 2 q.disk)) :
    restrictField (hv q O) (hfield q.disk) = chg 2 (hv q O) (q.coord ∘ S04.cayley) (restrictField O L) := by
  have h1 := h.coord_conf
  have h2 := hv_conf (O := O) h
  have h3 : restrictField (offPole q) (S05.unitField 2 q.disk) = chg 2 (offPole q) q.coord L := by
    refine P11.pullAdd_of_relation (b := corr 2 q.coord) h1 (h1.corr_cont 2) ?_
    have := hp.1
    rwa [show (fun z => 2 * Real.log ‖deriv q.coord z‖) = corr 2 q.coord from funext fun z => (corr_two _ z).symm] at this
  have hO : offPole q ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  rw [S03S2.chg_rest 2 (coord_cay_conf h) le_top, ← chg_comp 2 h1 h2 L, ← h3, S03S2.chg_rest 2 h2 hO, unit_eq,
    ← S03S2.rest_chg 2 conf_cayley (hv_le q O), back_eq]

variable (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points O = points D₂ ∩ points O)
include h₁ h₂ hO

theorem field_edge {L₁ L₂ : PlaneField} (p₁ : q₁.Pulls 2 L₁ (S05.unitField 2 q₁.disk))
    (p₂ : q₂.Pulls 2 L₂ (S05.unitField 2 q₂.disk)) (hL : restrictField O L₁ = restrictField O L₂) :
    restrictField (hv q₁ O) (hfield q₁.disk) = chg 2 (hv q₁ O) (hψ q₁ q₂) (hfield q₂.disk) := by
  have hc := hψ_conf h₁ h₂ hO
  have hc' : Conf (hψ q₁ q₂) (hv q₁ O) (hv q₂ O) := ⟨hc.diff, hc.inj, fun z hz => by
    rw [points_hv] at hz ⊢
    have := hψ_spec h₁ h₂ hO hz.1 hz.2
    exact ⟨this.1, by rw [this.2]; exact hz.2⟩⟩
  rw [← S03S2.chg_rest 2 hc' (hv_le q₂ O), field_read h₂ L₂ p₂, field_read h₁ L₁ p₁,
    chg_comp 2 (coord_cay_conf h₂) hc', hL]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) _
  rw [points_hv] at hz
  show value (q₁.embed _) = value (q₂.embed _)
  rw [(hψ_spec h₁ h₂ hO hz.1 hz.2).2]

/-- The rim points of the first caller go to the rim points of the second one. -/
theorem image_edge (A : Set Sph) :
    (fun x : ℝ => (hψ q₁ q₂ x).re) '' {x | x ∈ hI q₁ q₂ O ∧ q₁.embed (S04.cayley x) ∈ A} =
      {y | y ∈ hI q₂ q₁ O ∧ q₂.embed (S04.cayley y) ∈ A} := by
  have key : ∀ {q₁ q₂ : QuantumChart} {D₁ D₂ : Window}, Fits q₁ D₁ → Fits q₂ D₂ →
      points D₁ ∩ points O = points D₂ ∩ points O → ∀ x, x ∈ hI q₁ q₂ O → q₁.embed (S04.cayley x) ∈ A →
      (hψ q₁ q₂ x).re ∈ hI q₂ q₁ O ∧ q₂.embed (S04.cayley ((hψ q₁ q₂ x).re : ℝ)) ∈ A ∧
        (hψ q₂ q₁ ((hψ q₁ q₂ x).re : ℝ)).re = x := by
    intro q₁ q₂ D₁ D₂ h₁ h₂ hO x hx hA
    have e := hψ_rim h₁ h₂ hO hx
    have hc : S04.cayley (x:ℂ) ∈ cB := cay_cB (by simp)
    have s := transit_spec h₁ h₂ hO hc hx.2.1
    have b := transit_back h₁ h₂ hO hc hx.2.1
    have n1 : S04.cayley (x:ℂ) ≠ 1 := fun h => by
      have h1 := P91.cayley_eq x
      rw [h, eq_comm, sub_eq_self, div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · simp at h1
      · exact P91.den_ne x h1
    refine ⟨⟨fun h0 => hx.2.2.2 ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← e, h0]
    · rw [e, s.2.1]; exact hx.2.1
    · rw [e, b]; exact n1
    · rw [e, b]; exact fun h => hx.1 (P91.cayley_inj h)
    · rw [e, s.2.1]; exact hA
    · show (uncayley (transit q₂ q₁ (S04.cayley ((hψ q₁ q₂ x).re : ℝ)))).re = x
      rw [e, b, uncayley_cayley (by simp)]; rfl
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨(key h₁ h₂ hO x hx hA).1, (key h₁ h₂ hO x hx hA).2.1⟩
  · rintro ⟨hy, hA⟩
    obtain ⟨k1, k2, k3⟩ := key h₂ h₁ hO.symm y hy hA
    exact ⟨_, ⟨k1, k2⟩, k3⟩

omit hO in
theorem hI_ae {m : Measure ℝ} (h0 : ∀ x, m {x} = 0) (hO : points D₁ ∩ points O = points D₂ ∩ points O) (A : Set Sph) :
    m {x | q₁.embed (bd x) ∈ A ∩ onSphere O} = m {x | x ∈ hI q₁ q₂ O ∧ q₁.embed (S04.cayley x) ∈ A} := by
  have hs : ∀ c : ℂ, m {x : ℝ | q₁.embed (S04.cayley x) ∈ onSphere O ∧ transit q₁ q₂ (S04.cayley x) = c} = 0 := by
    intro c
    haveI : NullSingletonClass m := ⟨h0⟩
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) m
    have := transit_inj h₁ h₂ hO ⟨cay_cB (z := (x:ℂ)) (by simp), hx.1⟩ ⟨cay_cB (z := (y:ℂ)) (by simp), hy.1⟩ (hx.2.trans hy.2.symm)
    exact P91.cayley_inj this
  refine measure_congr ?_
  have a1 : ∀ᵐ x ∂m, x ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (h0 0)
  have a2 := measure_eq_zero_iff_ae_notMem.1 (hs 1)
  have a3 := measure_eq_zero_iff_ae_notMem.1 (hs (S04.cayley (0:ℝ)))
  filter_upwards [a1, a2, a3] with x x1 x2 x3
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have h : q₁.embed (bd x) ∈ A ∩ onSphere O := h
    rw [bd_ne x1] at h
    exact ⟨⟨x1, h.2, fun e => x2 ⟨h.2, e⟩, fun e => x3 ⟨h.2, e⟩⟩, h.1⟩
  · show q₁.embed (bd x) ∈ A ∩ onSphere O
    rw [bd_ne x1]; exact ⟨h.2, h.1.2.1⟩

/-- **Locality of the boundary length.** -/
theorem length_local {L₁ L₂ : PlaneField} (p₁ : q₁.Pulls 2 L₁ (S05.unitField 2 q₁.disk))
    (p₂ : q₂.Pulls 2 L₂ (S05.unitField 2 q₂.disk)) (hL : restrictField O L₁ = restrictField O L₂)
    (g₁ : GoodDisk q₁.disk) (g₂ : GoodDisk q₂.disk) :
    ((q₁.disk.2.2 : Measure ℂ).map q₁.embed).restrict (onSphere O) =
      ((q₂.disk.2.2 : Measure ℂ).map q₂.embed).restrict (onSphere O) := by
  have hm : MeasurableSet (onSphere O) := (open_on O).measurableSet
  have at0 : ∀ {d : DiskState}, GoodDisk d → ∀ x, halfLength 2 (hfield d) {x} = 0 := fun {d} g x => by
    obtain ⟨s, -, hs⟩ := g.circle
    refine measure_mono_null (fun y hy => ?_) (show halfLength 2 (hfield d) (bd ⁻¹' {bd x}) = 0 by
      rw [← Measure.map_apply measurable_bd (measurableSet_singleton _), ← g.len]; exact hs.2.2.1 _)
    rw [mem_singleton_iff.1 hy]; rfl
  have hr : ∀ {q : QuantumChart}, GoodDisk q.disk → ∀ A : Set Sph, MeasurableSet A →
      ((q.disk.2.2 : Measure ℂ).map q.embed).restrict (onSphere O) A =
        halfLength 2 (hfield q.disk) {x | q.embed (bd x) ∈ A ∩ onSphere O} := fun {q} g A mA => by
    rw [Measure.restrict_apply mA, Measure.map_apply q.continuous_embed.measurable (mA.inter hm), g.len,
      Measure.map_apply measurable_bd (q.continuous_embed.measurable (mA.inter hm))]; rfl
  ext A mA
  rw [hr g₁ A mA, hr g₂ A mA, hI_ae h₁ h₂ (at0 g₁) hO A, hI_ae h₂ h₁ (at0 g₂) hO.symm A, ← image_edge h₁ h₂ hO A]
  have e := edge_global S08L.flat_zero S08L.flat_zero g₁.crit g₂.crit (hv_le q₁ O)
    (fun x hx => hx.1) (hψ_edge h₁ h₂ hO) (field_edge h₁ h₂ hO p₁ p₂ hL)
    (B := {x | x ∈ hI q₁ q₂ O ∧ q₁.embed (S04.cayley x) ∈ A}) (fun x hx => hx.1)
    ((hI_open h₁ h₂ hO).measurableSet.inter ((q₁.continuous_embed.comp continuous_cayley).measurable mA))
  unfold halfLength boundaryInitial
  simp only [Measure.smul_apply, if_true]
  rw [e]

end CriticalFK.P223
