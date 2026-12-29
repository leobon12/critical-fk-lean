import CriticalFK.P62BoundarySequence
import CriticalFK.P62BoundaryIdentify
import MoT.S03S2AA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

theorem disk_family_subsequence (hE : E1_Existence)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Countable ι] (z r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (Z : ∀ i, Ω → Fld (S01.diskWindow (z i) (r i)))
    (hZ : ∀ i, Measurable (Z i)) (hLaw : ∀ i, P.map (Z i) = S01.diskLaw (z i) (r i))
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝[<] 2)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ ω ∂P, ∀ i,
      Limit (edgeInterval (z i) (r i)) (a ∘ b) (S03F1.evenFld (halfBallW (z i) (r i)) (Z i ω))
        (boundaryReference (z i) (r i) (Z i ω)) := by
  choose F hFc hFt hF using fun i => exists_family (isOpen_Ioo (a := z i - r i) (b := z i + r i))
  haveI (i : ι) : Countable (F i) := (hFc i).to_subtype
  let J := Σ i, F i
  have hfg (j : J) : TendstoInMeasure P
      (fun n ω => ∫ x, j.2.val x ∂S04.boundaryBelow (a n) (edgeInterval (z j.1) (r j.1))
        (S03F1.evenFld (halfBallW (z j.1) (r j.1)) (Z j.1 ω))) atTop
      (fun ω => ∫ x, j.2.val x ∂boundaryReference (z j.1) (r j.1) (Z j.1 ω)) := by
    have hf := hFt j.1 j.2.val j.2.property
    have H := (inProb_iff.mp (signed_near_boundary hE (hr j.1) j.2.val hf.1 hf.2.1 hf.2.2)).comp ht
    rw [← hLaw j.1] at H
    exact P62.inMeasure_pullback
      (f := fun n h => ∫ x, j.2.val x ∂S04.boundaryBelow (a n) (edgeInterval (z j.1) (r j.1))
        (S03F1.evenFld (halfBallW (z j.1) (r j.1)) h))
      (g := fun h => ∫ x, j.2.val x ∂boundaryReference (z j.1) (r j.1) h)
      (hZ j.1).aemeasurable H
  obtain ⟨b, hb, hconv⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hfg
  have hl : ∀ i, ∀ᵐ ω ∂P, S04.LocalFiniteOn (edgeInterval (z i) (r i))
      (boundaryReference (z i) (r i) (Z i ω)) := by
    intro i
    have H := Boundary.boundaryReference_local (z i) (r i)
    rw [← hLaw i] at H
    exact ae_of_ae_map (hZ i).aemeasurable H
  refine ⟨b, hb, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hl] with ω hω hl i
  exact hF i _ _ (below_locFin _ (fun n => ha (b n)) _) (hl i).1
    (fun K hKI hK => (hl i).2 K hK hKI) (fun f hf => hω ⟨i, f, hf⟩)

theorem disk_subsequence (hE : E1_Existence) {z r : ℝ} (hr : 0 < r)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) (ht : Tendsto a atTop (𝓝[<] 2)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ Z ∂S01.diskLaw z r,
      Limit (edgeInterval z r) (a ∘ b) (S03F1.evenFld (halfBallW z r) Z) (boundaryReference z r Z) := by
  letI := diskLaw_probability z r
  obtain ⟨b, hb, hlim⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) ha ht
  exact ⟨b, hb, hlim.mono fun h hh => hh ()⟩

theorem half_le_plane (z r : ℝ) : halfBallW z r ≤ hWin := fun x hx => hx.2

theorem plane_even_split (z r : ℝ) :
    ∃ Z : Fld ⊤ → Fld (S01.diskWindow z r), Measurable Z ∧ S01.wholePlaneLaw.map Z = S01.diskLaw z r ∧
      ∀ᵐ h ∂S01.wholePlaneLaw, ∃ w : ℂ → ℝ,
        ContinuousOn w (points (halfBallW z r) ∪ onLine (edgeInterval z r)) ∧
        restrictField (halfBallW z r) (S03F1.evenFld hWin h) =
          S03F1.evenFld (halfBallW z r) (Z h) + regular (halfBallW z r) w := by
  obtain ⟨Z, hZ, hLaw, hs⟩ := P62.plane_disk_split z r
  refine ⟨Z, hZ, hLaw, hs.mono ?_⟩
  rintro h ⟨w, hw, he⟩
  have htop : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => mem_univ _
  refine ⟨S03S2.evenFn w, (S03S2.evenFn_cont S03S2.ball_star hw).mono (S03A9A.line_sub z r), ?_⟩
  rw [S03S2A.rest_even htop le_top (half_le_plane z r)]
  calc
    _ = S03F1.evenFld (halfBallW z r) (restrictField (S01.diskWindow z r) h) :=
      (S03S2A.even_rest htop S03S2.ball_star le_top (S03S2.half_le z r) h).symm
    _ = S03F1.evenFld (halfBallW z r) (Z h + regular (S01.diskWindow z r) w) :=
      congrArg (S03F1.evenFld (halfBallW z r)) he
    _ = _ := by
      have hstar : MapsTo star (points (S01.diskWindow z r)) (points (S01.diskWindow z r)) := S03S2.ball_star
      have hle : halfBallW z r ≤ S01.diskWindow z r := S03S2.half_le z r
      rw [S03S2.even_add hstar hle, S03S2.even_reg hstar hle hw]

theorem reference_exists (hE : E1_Existence) : ∃ b, S04.BoundaryReferenceSubsequence b := by
  letI : IsProbabilityMeasure S01.wholePlaneLaw := S03A8.freeLaw_gauss.1
  let r : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose Z hZ hLaw hsplit using fun n => plane_even_split 0 (r n)
  obtain ⟨b, hb, hlim⟩ := disk_family_subsequence hE (fun _ : ℕ => 0) r hr Z hZ hLaw
    (fun n => P62.nearParameter_mem n |>.2) P62.nearParameter_tendsto
  let a := S01.nearParameter ∘ b
  have ha (n : ℕ) : a n ∈ Ioo (0 : ℝ) 2 := P62.nearParameter_mem (b n)
  have ht : Tendsto a atTop (𝓝[<] 2) := P62.nearParameter_tendsto.comp hb.tendsto_atTop
  have hgood : ∀ i, ∀ᵐ h ∂S01.wholePlaneLaw, ∀ k, EdgeEvent (a k) (edgeInterval 0 (r i))
      (S03F1.evenFld (halfBallW 0 (r i)) (Z i h)) := by
    intro i
    have H := disk_edge (z := 0) (r := r i) ha
    rw [← hLaw i] at H
    exact ae_of_ae_map (hZ i).aemeasurable H
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hsplit, ae_all_iff.2 hgood, plane_edge ha]
    with h hl hs hg hp
  have hv : ∀ i, ∃ μ, Vg (edgeInterval 0 (r i))
      (fun n => S04.boundaryBelow (a n) univ (S03F1.evenFld hWin h)) μ := by
    intro i
    obtain ⟨w, hw, he⟩ := hs i
    have H := limit_add (S03A9A.flat_half 0 (r i)) (fun n => (ha n).2)
      (tendsto_nhds_of_tendsto_nhdsWithin ht) (hl i) (hg i) hw
    rw [← he] at H
    change Vg _ _ _ at H
    simp only [below_restrict (half_le_plane 0 (r i)) (S03A9A.flat_half 0 (r i)) (subset_univ _) (hp _)] at H
    exact ⟨_, vague_restrict_source.mp H⟩
  choose μ hμ using hv
  have hcover : (univ : Set ℝ) ⊆ ⋃ i, edgeInterval 0 (r i) := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    apply mem_iUnion.2 ⟨n, ?_⟩
    change x ∈ Ioo (0 - ((n : ℝ) + 1)) (0 + ((n : ℝ) + 1))
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  exact ⟨_, Vg.glue (fun _ => isOpen_Ioo) (fun _ => subset_univ _) hcover
    (below_locFin _ (fun n => (ha n).2) _) hμ⟩

end CriticalFK.P62.Boundary
