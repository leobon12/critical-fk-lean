import CriticalFK.P1877Family
import CriticalFK.H20Plan

/-! P1877: `H20.Gap8` from the two events of the fields (`Cutoffs`, `Pairings`) and the four deterministic claims about one recipe
(`Access`, `Scenes`, `Cheap`, `Passage`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The recipes work on an event `Reg` of the fields, for a list of members of the family. -/
theorem crossing {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {f : Frame} (hf : f.Good)
    {kt : f.Key → Kit} (hok : ∀ κ I, RecipeOK ((kt κ).R I))
    (hk : ∀ κ, (f.rm κ.1 κ.2.2.1).Good → 8 * f.d ≤ dist (f.Z (κ.2.2.2 0)) (f.Z (κ.2.2.2 1)) →
      (kt κ).Good (f.rm κ.1 κ.2.2.1) (fun j => f.Z (κ.2.2.2 j)) f.ξ.val f.lo f.hi f.d f.e f.r.corridor f.a f.lam (κ.2.1.1:ℝ))
    {N : ℕ} (E : Fin (N+1) ≃ Σ κ : f.Key, Finset (Fin (kt κ).N)) {c : S15.GridCode} (hc : Safe c) {Reg : Set (S15.LocalPair shellWindow)}
    (hR : ∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg →
      Fits f.lo f.hi (actualShell c) (S18.weight f.ξ.val (actualShell c).label) (P569.fieldMetric f.ξ f.D F.1)) (A : ℝ)
    (V : Set Chart) (p₀ p₁ : Chart) (hV : IsOpen V) (hdV : disk c ⊆ V) (h0 : p₀ ∉ disk c) (h1 : p₁ ∉ disk c) :
    ∃ pick : FieldPair → Fin f.M → ℚ → Fin f.r.bins → Fin (N+1), (∀ j b k, Measurable fun F => pick F j b k) ∧
      ∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg → Visits (P569.fieldMetric f.ξ f.D F.1) c V p₀ p₁ →
        ∀ j, ∀ b ∈ f.H, ∀ k, ∀ p q : Chart,
          H20.MetricFit f.r f.a A f.e (sub (actualShell c) (f.z j) f.s f.m) k (P569.fieldMetric f.ξ f.D (shift F.1 (b:ℝ)))
            (S18.weight f.ξ.val ((actualShell c).label + f.m)) p q →
          (E (pick F j b k)).1.1 = j ∧ (E (pick F j b k)).1.2.1.1 = b ∧ (E (pick F j b k)).1.2.2.1 = k ∧
            Crosses (P569.fieldMetric f.ξ f.D (F.1 + regular ⊤ (((kt (E (pick F j b k)).1).R (E (pick F j b k)).2).placed (actualShell c))))
              (disk c) V p₀ p₁ p q (P02.internalDistance (P569.fieldMetric f.ξ f.D (shift F.1 (b:ℝ)))
                (placed (sub (actualShell c) (f.z j) f.s f.m) (band f.r.scale)) p q)
              (f.r.corridor + 8 * f.e) f.a f.e (S18.weight f.ξ.val ((actualShell c).label + f.m)) := by
  set w := S18.weight f.ξ.val (actualShell c).label with hw
  have hopB : ∀ (j : Fin f.M) (k : Fin f.r.bins), IsOpen (coord (actualShell c) ⁻¹' (f.rm j k).Bd) := fun j k =>
    ((spotHomeo (f.z j) hf.packed.2.1).isOpenMap _ (band_open _)).preimage (coord_continuous _)
  -- the selection, read from the field
  let Sel : Fin (N+1) → Set FieldPair := fun α => {F |
    (∀ j k, P1465.localDist f.ξ f.D V hV F.1 (![p₀, p₁] j, point (actualShell c) (f.Z ((E α).1.2.2.2 j))) ≤
      P1465.localDist f.ξ f.D V hV F.1 (![p₀, p₁] j, point (actualShell c) (f.Z k))) ∧
    ∀ g, g ∈ (E α).2 ↔ ∀ v ∈ (kt (E α).1).Y ((kt (E α).1).side g),
      P1465.localDist f.ξ f.D _ (hopB (E α).1.1 (E α).1.2.2.1) F.1 (point (actualShell c) ((kt (E α).1).g g), point (actualShell c) v) ≤
        ENNReal.ofReal ((kt (E α).1).θ * w)}
  have hmeas : ∀ {S : Set Chart} (hS : IsOpen S) (y z : Chart), Measurable fun F : FieldPair => P1465.localDist f.ξ f.D S hS F.1 (y, z) :=
    fun hS y z => (P1465.localDist_measurable (W := ⊤) hf.crit hS le_top).comp (measurable_fst.prodMk measurable_const)
  have hSel : ∀ α, MeasurableSet (Sel α) := fun α => by
    have h1 : MeasurableSet {F : FieldPair | ∀ (j : Fin 2) (k : Fin (f.n+1)),
        P1465.localDist f.ξ f.D V hV F.1 (![p₀, p₁] j, point (actualShell c) (f.Z ((E α).1.2.2.2 j))) ≤
          P1465.localDist f.ξ f.D V hV F.1 (![p₀, p₁] j, point (actualShell c) (f.Z k))} := by
      simp only [ofPred_forall]
      exact .iInter fun j => .iInter fun k => measurableSet_le (hmeas hV _ _) (hmeas hV _ _)
    have hg : ∀ g, MeasurableSet {F : FieldPair | ∀ v ∈ (kt (E α).1).Y ((kt (E α).1).side g),
        P1465.localDist f.ξ f.D _ (hopB (E α).1.1 (E α).1.2.2.1) F.1 (point (actualShell c) ((kt (E α).1).g g), point (actualShell c) v) ≤
          ENNReal.ofReal ((kt (E α).1).θ * w)} := fun g => by
      simp only [ofPred_forall]
      exact .biInter (Finset.countable_toSet _) fun v _ => measurableSet_le (hmeas _ _ _) measurable_const
    have h2 : MeasurableSet {F : FieldPair | ∀ g, g ∈ (E α).2 ↔ ∀ v ∈ (kt (E α).1).Y ((kt (E α).1).side g),
        P1465.localDist f.ξ f.D _ (hopB (E α).1.1 (E α).1.2.2.1) F.1 (point (actualShell c) ((kt (E α).1).g g), point (actualShell c) v) ≤
          ENNReal.ofReal ((kt (E α).1).θ * w)} := by
      rw [ofPred_forall]
      refine .iInter fun g => ?_
      by_cases h : g ∈ (E α).2
      · simp only [h, true_iff]; exact hg g
      · simp only [h, false_iff]; exact (hg g).compl
    exact h1.inter h2
  choose pick hpm hps using fun t : Fin f.M × ℚ × Fin f.r.bins => exists_pick
    (Finset.univ.filter fun α : Fin (N+1) => (E α).1.1 = t.1 ∧ (E α).1.2.1.1 = t.2.1 ∧ (E α).1.2.2.1 = t.2.2) hSel
  refine ⟨fun F j b k => pick (j, b, k) F, fun j b k => hpm _, ?_⟩
  have hW := ae_all_iff.2 fun α : Fin (N+1) =>
    weighted_ae hf.crit hx (P569.placed_smooth (hok (E α).1 (E α).2) (actualShell c))
  have hB := ae_all_iff.2 fun j : Fin f.M => ae_all_iff.2 fun k : Fin f.r.bins => local_ae hf.crit hx (hopB j k)
  filter_upwards [hR, length_ae hf.crit hx, local_ae hf.crit hx hV, hB, hW] with F hR hm hlV hlB hW hF hvis j b hb k p q hfit
  have hsel : ∀ α, F ∈ Sel α ↔ Frame.Selects kt (actualShell c) w (P569.fieldMetric f.ξ f.D F.1) V ![p₀, p₁] (E α).1 (E α).2 := fun α => by
    unfold Frame.Selects Kit.OpenAt
    simp only [hlV, hlB]
    rfl
  obtain ⟨i, I, hI⟩ := Frame.exists_member kt (actualShell c) w (P569.fieldMetric f.ξ f.D F.1) V ![p₀, p₁] j
    ⟨b, Finset.mem_insert_of_mem hb⟩ k
  obtain ⟨g1, g2⟩ := hps (j, b, k) F ⟨E.symm ⟨(j, ⟨b, Finset.mem_insert_of_mem hb⟩, k, i), I⟩, by simp,
    (hsel _).2 (by rw [E.apply_symm_apply]; exact hI)⟩
  replace g2 := (hsel _).1 g2
  have hWα := hW (pick (j, b, k) F)
  obtain ⟨-, e1, e2, e3⟩ := Finset.mem_filter.1 g1
  refine ⟨e1, e2, e3, ?_⟩
  change Crosses (P569.fieldMetric f.ξ f.D (F.1 + regular ⊤ (((kt (E (pick (j, b, k) F)).1).R (E (pick (j, b, k) F)).2).placed
    (actualShell c)))) _ _ _ _ _ _ _ _ _ _ _
  generalize E (pick (j, b, k) F) = α at g2 hWα e1 e2 e3 ⊢
  obtain ⟨⟨j', ⟨b', hb'⟩, k', i'⟩, I'⟩ := α
  simp only at e1 e2 e3
  subst e1 e2 e3
  exact Frame.effect hf hk hc hV hdV h0 h1 hm (hR hF) hvis g2 hWα hfit

theorem assembly (hA : Access) (hS : Scenes)
    (hcut : ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
      ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), Cutoffs x.val ξ D)
    (hpair : ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), Pairings x.val)
    (hC : Cheap) (hP : Passage) : CriticalFK.H20.Gap8 := by
  intro ξ D hD Ω _ _ x a A e η r M z s ha haA he hea hη hr hz
  have hx := x.property.1
  obtain ⟨lo, hi, R₀, hmod, hRm, hRη, hRF⟩ := hcut ξ D hD Ω x (η/2) (by positivity)
  have hcor := hr.2.1
  have hl := (hmod 0).1
  obtain ⟨m, hm⟩ := offset ξ.2 (ε := lo 0 / (2 * (r.corridor + 10 * e))) (by positivity)
  have hlam := weight_pos ξ.val m
  have hsmall : (r.corridor + 8 * e) * S18.weight ξ.val m + 2 * (e * S18.weight ξ.val m) ≤ lo 0 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hm
    linarith
  obtain ⟨C, hCpos, hCar⟩ := around hmod
  obtain ⟨n₁, hn₁⟩ := exists_rad (show 0 < lo 0 / 8 by positivity)
  have hd : 0 < min (1/40) (hi n₁ / 10) := lt_min (by norm_num) (by have := (hmod n₁).2; positivity)
  obtain ⟨n, Z, hZ2, hZ⟩ := select hmod hd (show 0 < e * S18.weight ξ.val m by positivity)
  refine ⟨m, r.corridor + 8 * e, a, C, by positivity, ha, hCpos, fun H => ?_⟩
  let f : Frame := ⟨ξ, D, r, M, z, s, lo, hi, a, e, min (1/40) (hi n₁ / 10), m, n, Z, H⟩
  have hf : f.Good := ⟨hD, hr, hz, hmod, he, hea, hd, min_le_left _ _, hsmall,
    ⟨n₁, hn₁, by have := min_le_right (1/40) (hi n₁ / 10); change 10 * min (1/40) (hi n₁ / 10) ≤ hi n₁; linarith⟩, hZ2, hZ⟩
  obtain ⟨kt, hk1, hk2⟩ := f.kits hf hA hS hC hP
  have : Nonempty (Σ κ : f.Key, Finset (Fin (kt κ).N)) :=
    ⟨⟨(⟨0, hz.1⟩, ⟨0, Finset.mem_insert_self _ _⟩, ⟨0, hr.1.1⟩, fun _ => 0), ∅⟩⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Σ κ : f.Key, Finset (Fin (kt κ).N))).ne'
  let E : Fin (N+1) ≃ Σ κ : f.Key, Finset (Fin (kt κ).N) := (Fintype.equivFinOfCardEq hN).symm
  obtain ⟨R₁, M₀, hR1m, hR1η, hR1F⟩ := hpair Ω x (N+1) (fun α => (kt (E α).1).R (E α).2) (fun α => (hk1 _ _).1) (η/2) (by positivity)
  let L : P567.Layout := ⟨N, fun α => (kt (E α).1).R (E α).2, fun α => (E α).1.1, fun α => (E α).1.2.1.1,
    fun α => (fun w => z (E α).1.1 + s * w) '' r.V (E α).1.2.2.1⟩
  refine ⟨L, fun α => (E α).1.1, fun α => (E α).1.2.2.1, R₀ ∩ R₁, M₀, fun α => ⟨(hk1 _ _).1, ?_⟩, fun _ => rfl, fun _ => rfl,
    hRm.inter hR1m, ?_, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨g1, g2, g3⟩ := region_ok hr (E α).1.2.2.1 hz.2.1 (hz.2.2.1 (E α).1.1)
    refine ⟨g1, g2, g3.trans fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩, (hk1 (E α).1 (E α).2).2⟩
  · refine (measure_mono fun F hF => ?_).trans ((measure_union_le _ _).trans ((add_le_add hRη hR1η).trans (le_of_eq ?_)))
    · by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hF ⟨h.1, h.2⟩
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · filter_upwards [hR1F c hc] with F h hF α
    exact h hF.2 α
  · filter_upwards [hRF c hc, length_ae hD hx] with F h hm hF p q hp hq
    have hR := P1450.radius_pos c
    have e1 : {w : Chart | shellGeometry.inner * (actualShell c).radius < dist w.1 (actualShell c).center ∧
        dist w.1 (actualShell c).center < shellGeometry.enlargement * (actualShell c).radius} =
        coord (actualShell c) ⁻¹' {v | 1 < ‖v‖ ∧ ‖v‖ < 4} := by
      have k1 : shellGeometry.inner = 1 := by norm_num [shellGeometry]
      have k2 : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
      ext v
      simp only [mem_ofPred_eq, mem_preimage, coord_norm hR, k1, k2]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    rw [coord_norm hR] at hp hq
    rw [e1]
    exact hCar _ _ _ (full_of_safe hc) (weight_pos _ _) hm (h hF.1) p q (by nlinarith) (by nlinarith)
  · intro V p₀ p₁ hV hdV h0 h1
    exact crossing hx hf (fun κ I => (hk1 κ I).1) hk2 E hc (Reg := R₀ ∩ R₁)
      ((hRF c hc).mono fun F h hF => h hF.1) A V p₀ p₁ hV hdV h0 h1

end CriticalFK.P1877
