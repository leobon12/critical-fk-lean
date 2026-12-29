import CriticalFK.P227Offset
import CriticalFK.P231Charts
import CriticalFK.S11DefsPathData

/-! P227: two charts whose domains agree in a window, and whose fields differ there by the difference of the means,
satisfy `S11.SameInside`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11 P223

variable {q₁ q₂ : QuantumChart} {D₁ D₂ V : Window}

/-- The part of the disk which the chart sends into the window. -/
def inV (q : QuantumChart) (V : Window) : Window := win (IGBlueprint.D ∩ q.embed ⁻¹' onSphere V)

theorem points_inV (q : QuantumChart) (V : Window) : points (inV q V) = IGBlueprint.D ∩ q.embed ⁻¹' onSphere V :=
  (Metric.isOpen_ball.inter ((open_on V).preimage q.continuous_embed)).interior_eq

theorem inV_off (q : QuantumChart) (V : Window) : inV q V ≤ offPole q := fun z hz => by
  have hz : z ∈ points (inV q V) := hz
  show z ∈ points (offPole q)
  rw [points_inV] at hz; rw [points_offPole, poles_closed]
  exact ⟨hz.1, ne_pole hz.2⟩

theorem inV_disk (q : QuantumChart) (V : Window) : inV q V ≤ dWin := fun z hz => by
  have hz : z ∈ points (inV q V) := hz
  rw [points_inV] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)

theorem coord_inV (h : Fits q₁ D₁) : Conf q₁.coord (inV q₁ V) (D₁ ⊓ V) := by
  have h1 := P231.coord_into h
  refine ⟨h1.diff.mono (inV_off _ _), h1.inj.mono (inV_off _ _), fun z hz => ⟨h1.maps (inV_off _ _ hz), ?_⟩⟩
  rw [points_inV] at hz; exact (coord_eq hz.2).2

theorem transit_conf (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points V = points D₂ ∩ points V) :
    Conf (transit q₁ q₂) (inV q₁ V) (offPole q₂) := by
  have hs : ∀ z ∈ points (inV q₁ V), transit q₁ q₂ z ∈ points (inV q₂ V) ∧
      q₂.coord (transit q₁ q₂ z) = q₁.coord z := fun z hz => by
    rw [points_inV] at hz
    have s := transit_spec h₁ h₂ hO (D_cB hz.1) hz.2
    refine ⟨?_, ?_⟩
    · rw [points_inV]; exact ⟨s.2.2.1 hz.1, by show q₂.embed _ ∈ onSphere V; rw [s.2.1]; exact hz.2⟩
    · show value (q₂.embed _) = value (q₁.embed _); rw [s.2.1]
  refine ⟨fun z hz => ?_, ?_, fun z hz => inV_off _ _ (hs z hz).1⟩
  · -- the inverse of the second coordinate
    have hc : Conf q₂.coord (offPole q₂) ⊤ := h₂.coord_conf
    have hw := inV_off _ _ (hs z hz).1
    have hd : HasDerivAt q₂.coord (deriv q₂.coord (transit q₁ q₂ z)) (transit q₁ q₂ z) :=
      ((hc.diff _ hw).differentiableAt ((offPole q₂).isOpen.mem_nhds hw)).hasDerivAt
    have hct : ContinuousAt (transit q₁ q₂) z := by
      have h1 := transit_cont h₁ h₂ hO
      rw [points_inV] at hz
      refine (h1 z ⟨D_cB hz.1, hz.2⟩).continuousAt ?_
      have ho : IsOpen (IGBlueprint.D ∩ q₁.embed ⁻¹' onSphere V) :=
        Metric.isOpen_ball.inter ((open_on V).preimage q₁.continuous_embed)
      exact mem_of_superset (ho.mem_nhds hz) fun w hw => ⟨D_cB hw.1, hw.2⟩
    have h1 := coord_inV (V := V) h₁
    have hd1 : HasDerivAt q₁.coord (deriv q₁.coord z) z :=
      ((h1.diff _ hz).differentiableAt ((inV q₁ V).isOpen.mem_nhds hz)).hasDerivAt
    have hev : ∀ᶠ w in 𝓝 z, q₂.coord (transit q₁ q₂ w) = q₁.coord w :=
      eventually_of_mem ((inV q₁ V).isOpen.mem_nhds hz) fun w hw => (hs w hw).2
    exact (HasDerivAt.of_comp_left hct hd hd1 (hc.deriv_ne hw) hev).differentiableAt.differentiableWithinAt
  · intro z hz w hw e
    rw [points_inV] at hz hw
    exact transit_inj h₁ h₂ hO ⟨D_cB hz.1, hz.2⟩ ⟨D_cB hw.1, hw.2⟩ e

/-- The reading in the first chart is the reading in the second one, moved by the change of the charts, plus the
constant. -/
theorem read_transit (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) (hO : points D₁ ∩ points V = points D₂ ∩ points V)
    {L₁ : Fld D₁} {L₂ : Fld D₂} {k₁ k₂ : Fld dWin} (p₁ : q₁.Pulls 0 L₁ k₁) (p₂ : q₂.Pulls 0 L₂ k₂) {G : Window}
    (hG : points G = points D₁ ∩ points V) {κ : ℝ}
    (hf : restrictField G L₁ = shift (restrictField G L₂) κ) :
    PullAdd (transit q₁ q₂) (fun _ => κ) k₂ (restrictField (inV q₁ V) k₁) := by
  have g1 : G ≤ D₁ := fun z hz => (hG.subset hz).1
  have g2 : G ≤ D₂ := fun z hz => ((hG.trans hO).subset hz).1
  have c1 : Conf q₁.coord (inV q₁ V) G := by
    have := coord_inV (V := V) h₁
    exact ⟨this.diff, this.inj, fun z hz => hG.superset (this.maps hz)⟩
  have ct := transit_conf h₁ h₂ hO
  have r1 := P231.pulls_off h₁ 0 le_rfl (by rw [P231.Q_nil]; exact p₁)
  have r2 := P231.pulls_off h₂ 0 le_rfl (by rw [P231.Q_nil]; exact p₂)
  have hoff : ∀ q : QuantumChart, offPole q ≤ dWin := fun q z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have e : restrictField (inV q₁ V) k₁ =
      chg 0 (inV q₁ V) (transit q₁ q₂) k₂ + regular (inV q₁ V) fun _ => κ := by
    rw [← S03S2.rest_rest (inV_off q₁ V) (hoff q₁) k₁, r1, S03S2.chg_rest 0 (P231.coord_into h₁) le_rfl,
      S03S2.rest_chg 0 (P231.coord_into h₁) (inV_off q₁ V), ← S03S2.chg_rest 0 c1 g1 L₁, hf]
    rw [shift, S03S2.chg_add 0 c1 _ continuousOn_const]
    congr 1
    rw [S03S2.chg_rest 0 c1 g2 L₂, ← S03S2.chg_rest 0 ct (hoff q₂) k₂, r2, S03S2.chg_rest 0 (P231.coord_into h₂) le_rfl,
      chg_comp 0 (P231.coord_into h₂) ct]
    refine S03S2.chg_congr' 0 (fun z hz => ?_) _
    rw [points_inV] at hz
    show value (q₁.embed _) = value (q₂.embed _)
    rw [(transit_spec h₁ h₂ hO (D_cB hz.1) hz.2).2.1]
  rw [e]
  intro φ
  have ct' : Conf (transit q₁ q₂) (inV q₁ V) dWin := ⟨ct.diff, ct.inj, fun z hz => hoff q₂ (ct.maps hz)⟩
  obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule ct'.diff ct'.inj ct'.maps (ct'.corr_cont 0)
  refine ⟨P φ, s1 φ, s4 φ, ?_⟩
  have h3 := s2 k₂ φ
  rw [S03S2.add_app]
  have h4 : chg 0 (inV q₁ V) (transit q₁ q₂) k₂ φ = k₂ (P φ) := by
    unfold chg; rw [h3]; simp [corr, P231.Q_nil]
  rw [h4, S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]

/-- **`S11.SameInside` for two charts.** -/
theorem same_inside {a b : PathData} (h₁ : Fits a.1 D₁) (h₂ : Fits b.1 D₂)
    (hO : points D₁ ∩ points V = points D₂ ∩ points V)
    {L₁ : Fld D₁} {L₂ : Fld D₂} {k₁ k₂ : Fld dWin} (p₁ : a.1.Pulls 0 L₁ k₁) (p₂ : b.1.Pulls 0 L₂ k₂) {G : Window}
    (hG : points G = points D₁ ∩ points V)
    (hf : restrictField G L₁ = shift (restrictField G L₂) ((a.2.1 - b.2.1) * S10.heightGap)) :
    SameInside V a b k₁ k₂ := by
  refine ⟨?_, read_transit h₁ h₂ hO p₁ p₂ hG hf⟩
  ext p
  exact ⟨fun h => ⟨(same_open h₁ h₂ hO h.2).1 h.1, h.2⟩, fun h => ⟨(same_open h₁ h₂ hO h.2).2 h.1, h.2⟩⟩

end CriticalFK.P227
