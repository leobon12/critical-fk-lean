import CriticalFK.P124Fam
import CriticalFK.P124Class
import CriticalFK.S06DefsLocal

/-! P124, part 7. The three clauses of `S06.LocalVersion`, for every parameter in `(0,2)` and every
strong metric which is the limit of the normalized LFPP metrics. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric PositiveQMetric IGBlueprint
open scoped ENNReal
open AllChargeCovariance AllChargeCovariance.Plane
namespace CriticalFK.P124

variable {G : LocalFun} {D : DistC → ContMetric} {U V : Window}

/-- `S06.LocalVersion` with a metric `D` in place of `S06.proxy`. -/
def LocalVersionFor (D : DistC → ContMetric) (F : LocalFun) : Prop :=
  (∀ U, Measurable (F U) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
      IsGFFPlusCont h P → ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, F U (restrictTo U (h ω)) z w = (D (h ω)).internal U z w) ∧
  (∀ U (μ : Measure (Fld U)), MoT.Anc.LocGFF U μ → IsConnected (points U) →
    ∀ᵐ h ∂μ, S06.InteriorMetric (points U) (F U h)) ∧
  (∀ (U V : Window), V ≤ U → ∀ μ : Measure (Fld U), MoT.Anc.LocGFF U μ →
    ∀ᵐ h ∂μ, ∀ p : S06.InteriorPath (points V),
      S06.length (F U h) p.1 0 1 = S06.length (F V (restrictField V h)) p.1 0 1)

theorem localVersion_iff (F : LocalFun) : S06.LocalVersion F ↔ LocalVersionFor S06.proxy F := Iff.rfl

/-- A witness restricted to a smaller domain. -/
def Wit.rest {k : Fld U} (w : Wit G k) (hVU : V ≤ U) (c : ℂ) (ρ : ℝ) (h1 : Metric.ball c ρ ⊆ points V)
    (h2 : Metric.ball c ρ ⊆ w.ball) : Wit G (restrictField V k) where
  c := c
  ρ := ρ
  M := w.M
  sub := h1
  len := w.len
  read W hW x y := by
    rw [MoT.S03S2.rest_rest (hW.trans h1) hVU]
    exact w.read W (hW.trans h2) x y

theorem Good.exists_rest {k : Fld U} (H : Good G k) (hVU : V ≤ U) {z : ℂ} (hz : z ∈ points V) :
    ∃ (w : Wit G k) (w' : Wit G (restrictField V k)), z ∈ w.ball ∧ z ∈ w'.ball ∧ w'.M = w.M := by
  obtain ⟨w, hw⟩ := H z (hVU hz)
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (V.isOpen.inter w.isOpen_ball) z ⟨hz, hw⟩
  exact ⟨w, w.rest hVU z ρ (fun x hx => (hb hx).1) (fun x hx => (hb hx).2), hw, Metric.mem_ball_self hρ, rfl⟩

theorem Good.rest {k : Fld U} (H : Good G k) (hVU : V ≤ U) : Good G (restrictField V k) := fun _ hz =>
  let ⟨_, w', _, h, _⟩ := H.exists_rest hVU hz
  ⟨w', h⟩

/-- Near a point of `V` the metrics of `U` and `V` agree. -/
theorem Good.near {k : Fld U} (H : Good G k) (hVU : V ≤ U) {x : ℂ} (hx : x ∈ points V) :
    ∀ᶠ z in 𝓝 x, met G k x z = met G (restrictField V k) x z := by
  obtain ⟨w, w', h1, h2, h3⟩ := H.exists_rest hVU hx
  filter_upwards [H.eventually w h1, (H.rest hVU).eventually w' h2] with z a b
  rw [a, b, h3]

/-- **Clause 3**: lengths of paths in `V`. -/
theorem Good.length_eq {k : Fld U} (H : Good G k) (hVU : V ≤ U) (p : S06.InteriorPath (points V)) :
    S06.length (Fam G U k) p.1 0 1 = S06.length (Fam G V (restrictField V k)) p.1 0 1 := by
  have H' := H.rest hVU
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, p.1 t ∈ points U := fun t ht => hVU (p.2 t ht)
  rw [length_eq_len H.data.glueMet (fun x y => H.fam_eq x.2 y.2) hU,
    length_eq_len H'.data.glueMet (fun x y => H'.fam_eq x.2 y.2) p.2]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] t,
      H.data.glueMet (lift p.1 hU t, lift p.1 hU s) = H'.data.glueMet (lift p.1 p.2 t, lift p.1 p.2 s) := by
    intro t ht
    have h1 := ((p.1.continuous.tendsto t).eventually (H.near hVU (p.2 t ht))).filter_mono
      (nhdsWithin_le_nhds (s := Icc 0 1))
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
    rw [← H.glue_eq, ← H'.glue_eq, lift_val hU ht, lift_val hU hs', lift_val p.2 ht, lift_val p.2 hs']
    exact hs
  apply le_antisymm
  · exact len_le_of_dist_le fun s t hs hst ht => dist_le_len_of_locally (fun t ht => (key t ht).mono fun _ h => h.le) hs hst ht
  · exact len_le_of_dist_le fun s t hs hst ht => dist_le_len_of_locally (fun t ht => (key t ht).mono fun _ h => h.ge) hs hst ht

/-- **Clause 1**: for a field of the plane the family is the internal metric. -/
theorem fam_plane {h : DistC} {M : ContMetric} (hM : M.IsLength)
    (hG : ∀ (U : Window) (z w : ℂ), G U (restrictTo U h) z w = M.internal U z w) (U : Window) {x y : ℂ}
    (hx : x ∈ points U) (hy : y ∈ points U) : Fam G U (restrictTo U h) x y = M.internal U x y := by
  have hr : ∀ W : Window, W ≤ U → restrictField W (restrictTo U h) = restrictTo W h := fun W hW => by
    rw [← MoT.S03F2.restrictField_eq_restrictTo, MoT.S03S2.rest_rest hW le_top, MoT.S03F2.restrictField_eq_restrictTo]
  have H : Good G (restrictTo U h) := fun z hz => by
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 U.isOpen z hz
    exact ⟨⟨z, ρ, M, hb, hM, fun W hW a b => by rw [hr W (hW.trans hb)]; exact hG W a b⟩, Metric.mem_ball_self hρ⟩
  have h1 := H.data.intDist_eq (W := points U) subset_rfl (continuous_val_toExt M) (fun w S hS a b => ?_) ⟨x, hx⟩ ⟨y, hy⟩
  · have e : {z : points U | (z : ℂ) ∈ points U} = univ := eq_univ_of_forall fun z => z.2
    rw [e, intDist_univ H.data.isLength_glueMet, ← H.glue_eq] at h1
    rw [H.fam_eq hx hy, h1]
    exact (internal_eq M _ x y).symm
  · let W : Window := ⟨w.ball, w.isOpen_ball⟩
    refine intDist_congr_subset (S := points W) (fun z hz => (hS hz).1) (fun a _ b _ => ?_) a b
    rw [← internal_eq, ← internal_eq, ← w.read W subset_rfl, hr W w.sub]
    exact hG W a b

theorem length_congr {S : Set ℂ} {E E' : ℂ → ℂ → ℝ≥0∞} (h : ∀ x ∈ S, ∀ y ∈ S, E x y = E' x y)
    (p : S06.InteriorPath S) : S06.length E p.1 0 1 = S06.length E' p.1 0 1 := by
  unfold S06.length
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 => iSup_congr fun hn => ?_
  have hm : ∀ i ≤ n, p.1 (t i) ∈ S := fun i hi => p.2 _ ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  exact Finset.sum_congr rfl fun i hi => h _ (hm i (Finset.mem_range.1 hi).le) _ (hm (i + 1) (Finset.mem_range.1 hi))

theorem interior_congr {S : Set ℂ} {E E' : ℂ → ℂ → ℝ≥0∞} (h : ∀ x ∈ S, ∀ y ∈ S, E x y = E' x y)
    (H : S06.InteriorMetric S E') : S06.InteriorMetric S E := by
  obtain ⟨a, b, c, d, e, f, g⟩ := H
  refine ⟨fun x hx => (h x hx x hx).trans (a x hx), fun x hx y hy => by rw [h x hx y hy]; exact b x hx y hy,
    fun x hx y hy => by rw [h x hx y hy, h y hy x hx]; exact c x hx y hy,
    fun x hx y hy z hz => by rw [h x hx y hy, h y hy z hz, h x hx z hz]; exact d x hx y hy z hz,
    e.congr fun p hp => h _ hp.1 _ hp.2, fun x hx ε hε => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := f x hx ε hε
    exact ⟨δ, hδ, fun y hy hd => h1 y hy (by rwa [h x hx y hy] at hd)⟩
  · rw [h x hx y hy, g x hx y hy]
    exact iInf_congr fun p => by rw [length_congr h p]

/-- **The local versions exist.** -/
theorem localVersion_of (H : Universal D G) : LocalVersionFor D (Fam G) := by
  refine ⟨fun U => ⟨measurable_Fam H.1 U, fun {Ω _} P _ h hh => ?_⟩, fun U μ hμ hU => ?_, fun U V hVU μ hμ => ?_⟩
  · filter_upwards [ae_plane H hh] with ω h1 z hz w hw
    exact fam_plane h1.1 h1.2 U hz hw
  · filter_upwards [ae_good H hμ] with k hk
    exact interior_congr (fun x hx y hy => hk.fam_eq hx hy) (hk.interior hU)
  · filter_upwards [ae_good H hμ] with k hk p
    exact hk.length_eq hVU p

/-- For every `γ ∈ (0,2)`. -/
theorem exists_localVersion {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hS : IsStrongLQGMetric γ D) (hD : LFPPLimit γ D) :
    ∃ F, LocalVersionFor D F := by
  obtain ⟨G, h1, h2⟩ := exists_universal hγ hγ2 hS hD
  exact ⟨Fam G, localVersion_of ⟨h1, h2⟩⟩

end CriticalFK.P124
