import CriticalFK.P42FullRadius
import MoT.S03A1BZD

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal
open scoped ENNReal NNReal Classical
namespace CriticalFK.P56.Boundary
open MoT MoT.Anc MoT.S03F1 MoT.S03A1B

theorem length_integral_cd {V : Window} (γ : ℝ) (h : Fld V) {J : Set ℝ}
    {s : ℝ} {f : ℝ → ℝ} (hc : HasCompactSupport f) (hfJ : tsupport f ⊆ J)
    (hb : ∀ x ∈ tsupport f, Metric.closedBall (rl x) (Real.exp (-s)) ⊆ points V) :
    (∫ x, f x ∂localLength γ J h (Real.exp (-s))) =
      ∫ x, f x * cd (γ / 2) 1 rl h s x := by
  have hm : Measurable (cd (γ / 2) 1 rl h s) := by
    have hh := cd_meas (h := fun _ : Unit => h) (lam := γ / 2) (σ := 1)
      (ι := rl) Complex.continuous_ofReal measurable_const s
    exact hh.comp (f := fun x : ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  exact int_dens hm (fun x => by unfold cd; positivity) (localLength_cd γ h hc hfJ hb)

theorem edge_circle_l1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {J : Set ℝ}
    {g : ℂ → ℂ → ℝ} {h : Ω → Fld V}
    (hUV : U ≤ V) (hJ : FlatEdge U J) (hJV : onLine J ⊆ points V)
    (hg : LipOn2 g (points V)) (hG : IsGauss V (edgeKer g) P h) (hm : Measurable h)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hfJ : tsupport f ⊆ J) :
    Integrable (fun ω => ∫ x, f x ∂edgeLen γ J (restrictField U (h ω))) P ∧
    ∃ r C s₀ : ℝ, 0 < r ∧ ∀ s ≥ s₀,
      Integrable (fun ω => ∫ x, f x ∂localLength γ J (h ω) (Real.exp (-s))) P ∧
      (∫ ω, |(∫ x, f x ∂localLength γ J (h ω) (Real.exp (-s))) -
        ∫ x, f x ∂edgeLen γ J (restrictField U (h ω))| ∂P) ≤ C * Real.exp (-(r * s)) := by
  haveI := hG.prob
  rw [← lk_one] at hG
  have h0 : γ / 2 ≠ 0 := by have := hγ.1; positivity
  obtain ⟨r, hr, A⟩ := alt_exists (X := ℝ) (ν := volume) (σ := 1) h0 zero_le_one (by simp) (by
    simp only [Module.finrank_self, Nat.cast_one]; nlinarith [hγ.1, hγ.2])
  have hir : (1 : ℝ) = 0 ∨ ∀ t, star (rl t) = rl t := Or.inr fun t => Complex.conj_ofReal t
  have hiso : Isometry rl := Complex.isometry_ofReal
  -- the averaged rule and the mollified circles, on a compact part of the edge
  have key : ∀ K ⊆ J, IsCompact K → ∃ (s₀ N C C' : ℝ) (D : Ω → ℝ → ℝ → ℝ), 0 ≤ C' ∧ Dn P volume K s₀ N C r D ∧
      (∀ ω s t, t ∈ K → s₀ ≤ s → edgeDens γ (restrictField U (h ω)) s t = D ω s t) ∧
      ∀ s ≥ s₀, ∀ a, 0 < a → a ≤ 1 → Alt P volume K C' r s (fun ω t => nd (γ / 2) 1 rl K (ck a) (h ω) s t)
        fun ω t => edgeDens γ (restrictField U (h ω)) s t := fun K hKJ hK => by
    have hKV : ∀ t ∈ K, rl t ∈ points V := fun t ht => hJV ⟨t, hKJ ht, rfl⟩
    obtain ⟨Λ, s₀, B, G, hR, hb, adm⟩ := bulk_geo hiso hir zero_le_one le_rfl hg hK hKV
    obtain ⟨s₁, h1⟩ := edgeDens_window (γ := γ) hUV hJ hK hKJ
    have hle : ∀ z, edgeBump z ≠ 0 → ‖z‖ ≤ 3 := fun z hz => (edgeBump_ne hz).2.le.trans (by norm_num)
    have a0 := adm edgeBump S10.edgeBump_smooth fun z hz => (hle z hz).trans (by norm_num)
    obtain ⟨⟨N, C, h2⟩, h3⟩ := A V g rl K Λ s₀ B edgeBump G hR a0 isEdgeMoll_edgeBump.dns hle
    obtain ⟨C', hC', h4⟩ := h3 204
    have e : ∀ s ≥ max s₀ s₁, ∀ ω, ∀ t ∈ K, edgeDens γ (restrictField U (h ω)) s t = nd (γ / 2) 1 rl K edgeBump (h ω) s t := fun s hs ω t ht =>
      h1 (h ω) s ((le_max_right _ _).trans hs) t ht
    have D := (h2 Ω _ P h hG hm).mono (le_max_left s₀ s₁)
    refine ⟨max s₀ s₁, N, C, C', _, hC', D, fun ω s t ht hs => ?_, fun s hs a ha ha1 => ?_⟩
    · exact (e s hs ω t ht).trans (nc_eq ht ((le_max_left _ _).trans hs)).symm
    · have hs0 := (le_max_left _ _).trans hs
      have a1 := adm (ck a) (ck_smooth ha) fun z hz => (ck_three ha ha1 z hz).trans (by norm_num)
      have h5 := h4 Ω _ P h hG hm (ck a) a1 (ck_prof ha ha1) (ck_three ha ha1) s hs0
      refine ⟨h5.meas, h5.int, fun f hf hf1 => le_of_eq_of_le (lintegral_congr fun ω => ?_) (h5.close f hf hf1)⟩
      congr 1
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      show f x * (_ - edgeDens γ (restrictField U (h ω)) s x) = _
      rw [e s hs ω x hx]
  have R : Rep P volume J r fun ω => edgeDens γ (restrictField U (h ω)) := fun K hKJ hK => by
    obtain ⟨s₀, N, C, C', D, -, h1, h2, -⟩ := key K hKJ hK
    exact ⟨s₀, N, C, D, h1, h2⟩
  have hA := edge_avg γ J fun ω => restrictField U (h ω)
  have hL : ∀ᵐ ω ∂P, LocalVague J (edgeSeq γ (restrictField U (h ω))) (edgeLen γ J (restrictField U (h ω))) := by
    filter_upwards [(R.loc hA).vague hJ.1] with ω ⟨μ, hμ⟩
    exact localVague_of_R hμ (edgeLen_eq (localVague_R hμ))
  obtain ⟨i1, C, s₀, hC, h1⟩ := R.conv hA hL hf hc hfJ
  obtain ⟨s₁, -, -, C', -, hC', -, -, h2⟩ := key (tsupport f) hfJ hc
  obtain ⟨s₂, h3⟩ := R.int hfJ hc
  obtain ⟨s₃, h4⟩ := alt_cd (s₁ := max s₁ s₂) (ν := volume) hiso hir
    zero_le_one le_rfl hg hc (fun t ht => hJV ⟨t, hfJ ht, rfl⟩) hG hm
    (lam := γ / 2) (dens := fun ω => edgeDens γ (restrictField U (h ω)))
    (fun s hs => h3 s ((le_max_right _ _).trans hs))
    (fun s hs a ha ha1 => h2 s ((le_max_left _ _).trans hs) a ha ha1)
  obtain ⟨A, hA0, hfA⟩ := bdd_test hf hc
  refine ⟨i1, r, C + A * C', max s₀ s₃, hr, fun s hs => ?_⟩
  obtain ⟨a, hb⟩ := h4 s ((le_max_right _ _).trans hs)
  have he : ∀ ω, (∫ x, f x ∂localLength γ J (h ω) (Real.exp (-s))) =
      ∫ x, f x * cd (γ / 2) 1 rl (h ω) s x := fun ω =>
    length_integral_cd γ (h ω) hc hfJ hb
  simp only [he]
  apply h1 s ((le_max_left _ _).trans hs) _ (A * C') (by positivity) a.meas
    (a.int.mono (fun ω hω => hω.bdd_mul hf.aestronglyMeasurable
      (ae_of_all _ (fun x => hfA x))))
  rw [mul_assoc]
  exact scale_l1 a.close hf.measurable hA0 hfA

end CriticalFK.P56.Boundary
