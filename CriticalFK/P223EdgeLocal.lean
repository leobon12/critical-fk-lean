import CriticalFK.P223Critical
import CriticalFK.P88Bulk
import MoT.S03A4F
import MoT.S03S2A

/-! P223: near every edge point a bare edge chart is a collar (Schwarz reflection), so two good
fields which agree in an edge chart have the same critical length on the whole edge. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P223
open S04 P87
open MoT.S03A2 hiding AreaGood
open MoT.Sk03

variable {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}

/-- The part of a window in a disk. -/
def part (V : Window) (x ρ : ℝ) : Window := V ⊓ win (Metric.ball (x : ℂ) ρ)

theorem mem_part {x ρ : ℝ} {z : ℂ} : z ∈ points (part V x ρ) ↔ z ∈ points V ∧ z ∈ Metric.ball (x : ℂ) ρ := by
  have h : points (win (Metric.ball (x : ℂ) ρ)) = Metric.ball (x : ℂ) ρ := Metric.isOpen_ball.interior_eq
  show z ∈ points V ∧ z ∈ points (win (Metric.ball (x : ℂ) ρ)) ↔ _
  rw [h]

theorem real_mem {x x₀ ρ : ℝ} : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) ρ ↔ x ∈ Ioo (x₀ - ρ) (x₀ + ρ) := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem part_flat {x₀ ρ : ℝ} (h : ∀ w ∈ Metric.ball (x₀ : ℂ) ρ, w ∈ points V ↔ 0 < w.im) :
    FlatEdge (part V x₀ ρ) (Ioo (x₀ - ρ) (x₀ + ρ)) := by
  refine ⟨isOpen_Ioo, fun x hx => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball _ (real_mem.2 hx)
  refine ⟨r, hr, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (h w (mem_part.1 h1).2).1 (mem_part.1 h1).1⟩
  · rintro ⟨h1, h2⟩; exact ⟨mem_part.2 ⟨(h w (hb h1)).2 h2, hb h1⟩, h1⟩

/-- The collar of the reflected chart. -/
def reflCollar (hJ : FlatEdge U J) (H : EdgeChart ψ V U I J g) {x₀ : ℝ} {Ψ : ℂ → ℂ} {ρ r : ℝ}
    (R : MoT.S03A4.Refl ψ V U I g x₀ Ψ ρ r) :
    Collar U (part V x₀ ρ) (Ioo (x₀ - ρ) (x₀ + ρ)) J :=
  have hinj : InjOn Ψ (Metric.ball (x₀ : ℂ) ρ) := R.inj (MoT.S03A4.edge_inj hJ H) H.1.inj
  have hp : points (win (Metric.ball (x₀ : ℂ) ρ)) = Metric.ball (x₀ : ℂ) ρ := Metric.isOpen_ball.interior_eq
  have hc : Conf Ψ (win (Metric.ball (x₀ : ℂ) ρ)) ⊤ :=
    ⟨by rw [hp]; exact R.diff, by rw [hp]; exact hinj, fun _ _ => trivial⟩
  { map := Ψ
    inv := sourceInverse (win (Metric.ball (x₀ : ℂ) ρ)) Ψ
    edge := g
    extension := Metric.ball (x₀ : ℂ) ρ
    extension_open := Metric.isOpen_ball
    extension_contains := by
      rintro z (hz | ⟨x, hx, rfl⟩)
      · exact (mem_part.1 hz).2
      · exact real_mem.2 hx
    analytic := R.diff.analyticOnNhd Metric.isOpen_ball
    injective := hinj
    inverse := fun z hz => sourceInverse_left hc (by rw [hp]; exact hz)
    inverse_analytic := by
      have h1 := (P88.openCollar hc).inverse_analytic
      have h2 : (P88.openCollar hc).extension = Metric.ball (x₀ : ℂ) ρ := hp
      rw [h2] at h1; exact h1
    edge_chart := by
      refine ⟨⟨R.diff.mono fun z hz => (mem_part.1 hz).2, hinj.mono fun z hz => (mem_part.1 hz).2,
        fun z hz => ?_⟩, part_flat R.dom, fun x hx => ?_⟩
      · have h1 := mem_part.1 hz
        rw [R.eqOn z h1.2 ((R.dom z h1.2).1 h1.1)]; exact H.1.maps h1.1
      · have hb := real_mem.2 hx
        refine ⟨(H.2.2 x (R.real x hb).1).1, ?_⟩
        have h2 : ContinuousAt Ψ (x : ℂ) := (R.diff.differentiableAt (Metric.isOpen_ball.mem_nhds hb)).continuousAt
        have h3 := h2.tendsto
        rw [(R.real x hb).2] at h3
        exact h3.mono_left nhdsWithin_le_nhds
    edge_values := fun x hx => (R.real x (real_mem.2 hx)).2
    edge_derivative := fun x hx => by
      have h1 := R.edge_deriv (MoT.S03A4.edge_inj hJ H) H.1.inj (real_mem.2 hx)
      rw [h1.2.2]; exact ⟨h1.2.1, Complex.ofReal_im _⟩ }

/-- **The local step.** -/
theorem edge_local {U₁ U₂ : Window} {J₁ J₂ : Set ℝ} (hJ₁ : FlatEdge U₁ J₁) (hJ₂ : FlatEdge U₂ J₂)
    {h₁ : Fld U₁} {h₂ : Fld U₂} (H₁ : CritGood J₁ h₁) (H₂ : CritGood J₂ h₂) (hV : V ≤ U₁) (hI : I ⊆ J₁)
    (H : EdgeChart ψ V U₂ I J₂ g) (e : restrictField V h₁ = chg 2 V ψ h₂) {x₀ : ℝ} (hx : x₀ ∈ I) :
    ∃ ρ > 0, ∀ B ⊆ Ioo (x₀ - ρ) (x₀ + ρ), MeasurableSet B →
      boundaryCritical U₁ J₁ h₁ B = boundaryCritical U₂ J₂ h₂ (g '' B) := by
  obtain ⟨Ψ, ρ, r, -, R⟩ := MoT.S03A4.exists_refl hJ₂ H hx
  refine ⟨ρ, R.pos, fun B hB mB => ?_⟩
  have hW : part V x₀ ρ ≤ V := fun z hz => (mem_part.1 hz).1
  have hIJ : Ioo (x₀ - ρ) (x₀ + ρ) ⊆ J₁ := fun x hx => hI (R.real x (real_mem.2 hx)).1
  have h := crit_cov hJ₁ hJ₂ H₁ H₂ (inclusion (hW.trans hV) (part_flat R.dom) hIJ) (reflCollar hJ₂ H R) ?_ mB hB
  · rw [show (inclusion (hW.trans hV) (part_flat R.dom) hIJ).edge '' B = B from image_id B] at h
    exact h
  · have h1 : EqOn Ψ ψ (points (part V x₀ ρ)) := fun z hz =>
      R.eqOn z (mem_part.1 hz).2 ((R.dom z (mem_part.1 hz).2).1 (mem_part.1 hz).1)
    have h2 : chargedField (V := part V x₀ ρ) 2 Ψ (fun _ => 0) h₂ = chg 2 (part V x₀ ρ) ψ h₂ := by
      refine Lib.N21_2Fin.pullAdd_congr_window h₂ h1 fun z hz => ?_
      rw [h1.deriv (part V x₀ ρ).isOpen hz, add_zero]
      unfold corr Q QuantumZipper.Qc; norm_num
    have h3 : chargedField (V := part V x₀ ρ) 2 id (fun _ => 0) h₁ = restrictField (part V x₀ ρ) h₁ := by
      rw [← MoT.S03S2.chg_incl 2 (hW.trans hV)]
      refine Lib.N21_2Fin.pullAdd_congr_window h₁ (fun _ _ => rfl) fun z _ => ?_
      rw [add_zero]; unfold corr Q QuantumZipper.Qc; norm_num
    show chargedField 2 id (fun _ => 0) h₁ = chargedField 2 Ψ (fun _ => 0) h₂
    rw [h2, h3, ← MoT.S03S2.rest_rest hW hV, e, MoT.S03S2.rest_chg 2 H.1 hW]

/-- **The whole edge.** -/
theorem edge_global {U₁ U₂ : Window} {J₁ J₂ : Set ℝ} (hJ₁ : FlatEdge U₁ J₁) (hJ₂ : FlatEdge U₂ J₂)
    {h₁ : Fld U₁} {h₂ : Fld U₂} (H₁ : CritGood J₁ h₁) (H₂ : CritGood J₂ h₂) (hV : V ≤ U₁) (hI : I ⊆ J₁)
    (H : EdgeChart ψ V U₂ I J₂ g) (e : restrictField V h₁ = chg 2 V ψ h₂)
    {B : Set ℝ} (hB : B ⊆ I) (mB : MeasurableSet B) :
    boundaryCritical U₁ J₁ h₁ B = boundaryCritical U₂ J₂ h₂ (g '' B) := by
  choose! ρ hρ hl using fun x₀ (hx : x₀ ∈ I) => edge_local hJ₁ hJ₂ H₁ H₂ hV hI H e hx
  obtain ⟨t, htI, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => Ioo (x - ρ x) (x + ρ x)) (s := I) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [hρ x hx]) (by linarith [hρ x hx]))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have : B = ∅ := by
      refine subset_eq_empty (hB.trans ht) (by simp)
    rw [this]; simp
  obtain ⟨x, hxt⟩ := htc.exists_eq_range hne
  have hxI : ∀ n, x n ∈ I := fun n => htI (hxt ▸ mem_range_self n)
  let O : ℕ → Set ℝ := fun n => Ioo (x n - ρ (x n)) (x n + ρ (x n))
  let C : ℕ → Set ℝ := fun n => B ∩ disjointed O n
  have hO : ∀ n, MeasurableSet (disjointed O n) := MeasurableSet.disjointed fun n => measurableSet_Ioo
  have hC : ∀ n, MeasurableSet (C n) := fun n => mB.inter (hO n)
  have hCd : Pairwise (Function.onFun Disjoint C) := fun i j hij =>
    (disjoint_disjointed O hij).mono inter_subset_right inter_subset_right
  have hCU : B = ⋃ n, C n := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun y hy => ?_).symm
    obtain ⟨z, hz, hy'⟩ := mem_iUnion₂.1 (ht (hB hy))
    rw [hxt] at hz; obtain ⟨n, rfl⟩ := hz
    exact mem_iUnion.2 ⟨n, hy'⟩
  have hgi := MoT.S03A4.edge_inj hJ₂ H
  have hgc := MoT.S03A4.edge_cont hJ₂ H
  have hCI : ∀ n, C n ⊆ I := fun n => inter_subset_left.trans hB
  rw [hCU, image_iUnion, measure_iUnion hCd hC, measure_iUnion]
  · refine tsum_congr fun n => hl (x n) (hxI n) _ (fun y hy => disjointed_subset O n hy.2) (hC n)
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    rw [hgi (hCI j hz) (hCI i hy) hzy] at hz
    exact disjoint_left.1 (hCd hij) hy hz
  · exact fun n => (hC n).image_of_continuousOn_injOn (hgc.mono (hCI n)) (hgi.mono (hCI n))

end CriticalFK.P223
