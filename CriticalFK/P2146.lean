import CriticalFK.P2146Design
import CriticalFK.P1548Plan
import CriticalFK.P2071Block
import CriticalFK.P2071Typical
import CriticalFK.P2149
import CriticalFK.P2150
import CriticalFK.P2151Plan
import CriticalFK.P2169
import CriticalFK.P2170
import CriticalFK.P2171
import CriticalFK.P2172
import CriticalFK.P2173
import CriticalFK.P2174
import CriticalFK.P2183

/-! P2146: **`P1548.Gap12`**, a good nice chart has positive mass at almost every sample. `explored`: almost every sample has an explored input in a given good set. `hit` (one good sample): if all charts had mass 0, the marks of the design could be taken from the
rational bands of ONE typical row of seeds, so that `P1548.Gap16` and `P1548.Gap17` give marks outside of the null set with a good nice chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2146
open I01 P1548
open K13 (Data IsExploration jointInput)
open P598 (BornAt core rest)
open P1995 (mix pieceAt)
open P2148 (Fine tt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

/-- **Almost every sample has a good explored input.** -/
theorem explored (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.U6_1b) (hy : IsSurface .free y) {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y)) {B : Set Full} (hB : ∀ᵐ r ∂jointInput y q, r ∈ B) :
    ∀ᵐ ω ∂y.primary.law, ∃ r ∈ B, surfaceInput y ω = r.1.1 := by
  obtain ⟨hp, hm⟩ := P589.SurfaceInputMeasurable_of .free Ω y hy
  have : IsMarkovKernel q := hq.1
  have hF : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have h4 : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  have : IsFiniteMeasure (inputLaw y) := by unfold inputLaw; infer_instance
  have h5 : SFinite (fieldInputLaw .marks y) := by rw [P1761.painted_eq hC h6 hy]; unfold P1761.painted; infer_instance
  have h1 : ∀ᵐ v ∂fieldInputLaw .marks y, ∃ r ∈ B, v.1 = r.1.1 := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hB] with v hv
    obtain ⟨d, hd⟩ := hv.exists
    exact ⟨_, hd, rfl⟩
  rw [P1761.painted_eq hC h6 hy] at h1
  have h2 : ∀ᵐ v ∂inputLaw y, ∃ r ∈ B, v = r.1.1 := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with v hv
    obtain ⟨d, hd⟩ := hv.exists
    exact hd
  exact ae_of_ae_map hm h2

/-- The times of the mark number k in rational bands. -/
def places (u : MosaicMarks) (k : ℕ) : Set ℝ := {t | ∃ lo hi : ℚ, lo < hi ∧ mosaicTime u (.mark lo hi k) = t}

theorem places_dense {u : MosaicMarks} {k : ℕ} (h : u.1 (4,[],k) ∈ Ioo (0 : ℝ) 1) : Dense (places u k) := by
  refine dense_of_exists_between fun {a b} hab => ?_
  obtain ⟨lo, h1, h2⟩ := exists_rat_btwn hab
  obtain ⟨hi, h3, h4⟩ := exists_rat_btwn h2
  refine ⟨_, ⟨lo, hi, by exact_mod_cast h3, rfl⟩, ?_, ?_⟩ <;> simp only [mosaicTime]
  · nlinarith [mul_pos (sub_pos.2 h3) h.1]
  · nlinarith [mul_lt_mul_of_pos_left h.2 (sub_pos.2 h3)]

theorem reads_mem {v : I01.SurfaceInput} {h : ℕ} {m : MosaicMarks} {J : List ℕ} {π : List Part} (H : ReadsAll v h m J π) : (∀ i ∈ J, ∃ P ∈ π, Reads v (mosaicRequests h) m i P) := by
  unfold ReadsAll at H
  induction H with
  | nil => intro i hi; cases hi
  | cons h1 _ ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · obtain ⟨P, p1, p2⟩ := ih i hi; exact ⟨P, List.mem_cons_of_mem _ p1, p2⟩

variable {ω : Ω} {r : Full} {V : S12.Address → K13.Visit} {K : Set ℂ} {W : Window}

/-- **A chart which reads the design is good and nice.** -/
theorem good_nice (h : Fine (tt r) V) (hin : surfaceInput y ω = r.1.1) {u : MosaicMarks} (T : P2071.Typical y (ω,u)) (F : P2183.Fit y ω u) (hK : IsCompact K) {π : List Part} {n : ℕ} (hπ : Fits r π)
    (hKn : pt '' K ⊆ ballUnion n) (hmeet : ∀ P ∈ π, (body r P ∩ ballUnion n).Nonempty) (hoff : ∀ ρ', Tiling r π ρ' → ∀ P ∈ ρ', Disjoint (body r P) (ballUnion n)) (hW : ∀ P ∈ π, body r P ⊆ pt '' points W)
    {e : LocalChartType} {J : List ℕ} (hT : Tiles r e.1.key.requests u J π) (t1 : Tidy e.1 J) (t2 : Stands y e (ω,u)) (t3 : Airy y e.1.key.requests J (ω,u)) : P598.Good .marks y K (points W) e (ω,u) ∧ Nice y K e (ω,u) := by
  obtain ⟨sep, ⟨bound, hst⟩, res⟩ := t2
  have hR : P1824.Real y e.1 (ω,u) := Eventually.mono hst fun j hj => hj.2
  have S : P2183.Site y ω r V u := ⟨hin, F.1, F.2.1, F.2.2.1, h, F.2.2.2.1, F.2.2.2.2.1, F.2.2.2.2.2.1, F.2.2.2.2.2.2⟩
  have piece : ∀ {i P}, Proper r.1.1 P → Reads r.1.1 (mosaicRequests e.1.key.requests) u i P → pieceAt y e.1.key.requests (ω,u) i = body r P := fun {i P} hP hQ => by
    by_cases hj : ∃ a m, P = .bridge a m
    · obtain ⟨a, m, rfl⟩ := hj; exact P2183.bridge_piece S hP hQ
    · exact P2151.place S.place hP hQ fun a m k => hj ⟨a, m, k⟩
  obtain ⟨ρ', J', o1, o2, o3⟩ := hT.others
  have hJ : ∀ i ∈ J, ∃ P ∈ π, pieceAt y e.1.key.requests (ω,u) i = body r P := fun i hi => by
    obtain ⟨P, p1, p2⟩ := reads_mem hT.block i hi; exact ⟨P, p1, piece (hπ.proper P p1) p2⟩
  have hJ' : ∀ i ∈ J', Disjoint (pieceAt y e.1.key.requests (ω,u) i) (ballUnion n) := fun i hi => by
    obtain ⟨P, p1, p2⟩ := reads_mem o3 i hi; rw [piece (o1.proper P p1) p2]; exact hoff ρ' o1 P p1
  have all : ∀ i, i ∈ J ∨ i ∈ J' ↔ i < (mosaicRequests e.1.key.requests).length := fun i => by
    rw [← List.mem_append, o2.mem_iff, List.mem_range]
  have hg : e.1.groups.getD e.2.val [] = J := by
    have h0 : e.2.val = 0 := by have := e.2.isLt; have := t1.2.1; omega
    rw [h0, t1.2.2.1]; rfl
  refine ⟨⟨⟨sep, ⟨bound, hst⟩, P2071.protects_of_apart T hR e.2 hK fun i hi hn => ?_⟩, res, P2071.inside_of_pieces T hR e.2 W.isOpen fun i hi => ?_⟩, J, t1, t3, n, hKn, fun i => ⟨fun hi => ⟨(all i).1 (.inl hi), ?_⟩, fun ⟨hi, hn⟩ => ?_⟩⟩
  · rw [hg] at hn
    exact ((hJ' i (((all i).2 hi).resolve_left hn)).symm).mono_left hKn
  · rw [hg] at hi
    obtain ⟨P, p1, p2⟩ := hJ i hi; rw [p2]; exact hW P p1
  · obtain ⟨P, p1, p2⟩ := hJ i hi; rw [p2]; exact hmeet P p1
  · exact ((all i).2 hi).resolve_right fun k => not_disjoint_iff_nonempty_inter.2 hn (hJ' i k)

/-- **One good sample.** -/
theorem hit (h : Fine (tt r) V) (hin : surfaceInput y ω = r.1.1) (S : P1860.Fit y ω) (hK : IsCompact K) (hKW : K ⊆ points W)
    (h16 : ∀ π ρ, Fits r π → Tiling r π ρ → ∃ (h : ℕ) (J l : List ℕ) (w₀ : Seeds) (V : Set Seeds), Line h J ∧ (∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) ∧ V ∈ 𝓝 w₀ ∧ ∀ᵐ w ∂seedsLaw, mix (tags π) w₀ w ∈ V → Tiles r h (mix (tags π) w₀ w,l) J π)
    (hu : ∀ᵐ u ∂mosaicMarkLaw, P2071.Typical y (ω,u) ∧ P2183.Fit y ω u ∧ ∀ (h : ℕ) (J : List ℕ) (π : List Part), Line h J → Fits r π → Tiles r h u J π → ∃ e : LocalChartType, e.1.key.requests = h ∧ Tidy e.1 J ∧ Stands y e (ω,u) ∧ Airy y h J (ω,u)) :
    ∃ e, mosaicMarkLaw {u | P598.Good .marks y K (points W) e (ω,u) ∧ Nice y K e (ω,u)} ≠ 0 := by
  by_contra hno
  push Not at hno
  let Q : MosaicMarks → Prop := fun u => (P2071.Typical y (ω,u) ∧ P2183.Fit y ω u ∧ ∀ (h : ℕ) (J : List ℕ) (π : List Part), Line h J → Fits r π → Tiles r h u J π → ∃ e : LocalChartType, e.1.key.requests = h ∧ Tidy e.1 J ∧ Stands y e (ω,u) ∧ Airy y h J (ω,u)) ∧
    ∀ e, ¬ (P598.Good .marks y K (points W) e (ω,u) ∧ Nice y K e (ω,u))
  have hQ : ∀ᵐ u ∂mosaicMarkLaw, Q u := hu.and (ae_all_iff.2 fun e => measure_eq_zero_iff_ae_notMem.1 (hno e))
  have hB : mosaicMarkLaw {u | ¬ Q u} = 0 := ae_iff.1 hQ
  have aff := affine_marks hB (bandMaps_countable (countable_singleton ((1,0) : ℝ × ℝ))) bandMaps_slope
  have nob : ∀ᵐ s ∂seedsLaw, ∀ (k : ℕ) (b : {b : ℚ × ℚ // b.1 < b.2}), mosaicTime (s,[]) (.mark b.1.1 b.1.2 k) ∉ {x : ℝ | ∃ a i k τ, BornAt r.1.1 a i k τ ∧ x = (τ : ℝ)} :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun b => P2068.mark_ae (P2150.births_countable (P2150.base_of h)) [] b.2 k
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  obtain ⟨s, s1, s2, s3⟩ := (aff.and (P872.interior_ae.and nob)).exists
  -- the design
  have G : P2149.Grown r.1.1 := hin ▸ P2149.grown_of S
  have H : Thin r.1.1 := hin ▸ ⟨fun ε hε => cores_small S hε, fun a ε hε => rest_small S a hε⟩
  have hz : ∀ a, core .marks r.1.1 a ⊆ rest .marks r.1.1 a 0 := hin ▸ fun a => (P2078.rest_zero S a).ge
  obtain ⟨π, ρ, n, d1, d2, d3, d4, d5, d6, d7⟩ := design h G H hz hK W.isOpen hKW (D := places (s,[])) (fun k => places_dense (s2 k)) (by
    rintro k τ ⟨lo, hi, h1, h2⟩ a i l hb
    exact s3 k ⟨(lo,hi), h1⟩ ⟨a, i, l, τ, hb, h2⟩)
  obtain ⟨h', J, l, w₀, V', j1, j2, j3, j4⟩ := h16 π ρ d1 d2
  have hT := tags_finite π
  have near := frequently_ae_iff.2 (P1995.near_pos j2 (mix_near (K := tags π) j3))
  have hm : ∀ k ∈ hT.toFinset, ∃ c ∈ bandMaps {((1,0) : ℝ × ℝ)}, w₀ (4,[],k) = c.1 * s (4,[],k) + c.2 := by
    intro k hk
    have hk' : k ∈ tags π := hT.mem_toFinset.1 hk
    obtain ⟨P, hP, x, φ, hu1⟩ := id hk'
    obtain ⟨lo, hi, l1, l2⟩ := d7 P hP k x φ hu1
    obtain ⟨w, z1, z2⟩ := (near.and_eventually j4).exists
    obtain ⟨lo', hi', l3, l4⟩ := reads_tag (z2 z1).block hP hu1
    obtain ⟨d, hd, e1⟩ := time_affine (mem_singleton ((1,0) : ℝ × ℝ)) one_ne_zero l1 l3 (by rw [l4, l2]; ring)
    refine ⟨d, hd, ?_⟩
    rw [← e1]
    simp [mix, hk']
  have h8 := s1 hT.toFinset l w₀ j2 hm
  rw [hT.coe_toFinset] at h8
  obtain ⟨w, z3, z1, z2⟩ := (near.and_eventually (h8.and j4)).exists
  have z4 := z2 z3
  obtain ⟨⟨v1, v2, v3⟩, v4⟩ := not_not.1 z1
  obtain ⟨e, rfl, t1, t2, t3⟩ := v3 h' J π j1 d1 z4
  exact v4 e (good_nice h hin v1 v2 hK d1 d3 d4 d5 d6 z4 t1 t2 t3)

/-- **The task.** All hypotheses are named statements. -/
theorem Gap12_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (hE : CriticalFK.I01.PrimaryExtractionExists) (hm : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P1548.Gap12 := by
  intro Ω _ _ y hy K W hK hKW
  have sf := P599.marks_sfinite
  obtain ⟨q, hq⟩ : K13.HasExploration (inputLaw y) := hy.2.2.2
  obtain ⟨B, b1, b2⟩ := P2150.Gap16_of hT hC h9 h6 hs h1 h3 h53 h53' h57 mixed dense clock Ω y hy q hq
  have g17 : CriticalFK.P1548.Gap17 := P2151.Gap17_plan h1 h3 hE hm (P2169.Gap1_of h1 h3) (P2170.Gap2_of h1 h3) (P2171.Gap3_of hT hC h9 h6 hs h1 h3 h53 h53' h57 mixed dense clock) (P2172.Gap4_of h1 h3) (P2173.Gap5_of h1 h3) (P2174.Gap6_of hC h6.1 h1 h3)
  obtain ⟨A', B', a1, a2, a3⟩ := g17 Ω y hy q hq
  have b3 := P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq
  filter_upwards [explored hC h6.1 hy hq (b1.and (a2.and b3)), a1, P1860.fit_ae h1 h3 hy, P2183.fit_ae h1 h3 hy, Measure.ae_ae_of_ae_prod (P2071.typical_ae h1 h3 hT h9 hy)] with ω ⟨r, ⟨r1, r2, V, r3⟩, hin⟩ c1 c2 c3 c4
  refine hit r3 hin c2.1 hK hKW (b2 r r1) ?_
  filter_upwards [c4, c3, a3 ω c1 r r2 hin] with u u1 u2 u3 using ⟨u1, u2, u3⟩

end CriticalFK.P2146
#print axioms CriticalFK.P2146.Gap12_of
