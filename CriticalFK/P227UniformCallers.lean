import CriticalFK.P227Compare

/-! Lemma 6.12 for the infinitely many copies of one caller pattern (pp. 101–102): one
finite list of interior markers of ONE caller is met, in the right direction, by every
passage of every caller with the same region and the same fan trace in V. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open P222

variable {F₀ F : SphereMap} {p₀ p : ℕ → Curve} {V : Set Sph}

/-- **A passage of a second caller is a foreign passage for the first.** -/
theorem foreign_passage {x₀ x : Sph} (hF : CallerMap F) (hF₀ : CallerMap F₀)
    (ag : Agree F₀ F p₀ p V) (hV : IsOpen V) (h₀ : S11.GeometricFan dWin x₀ p₀)
    (h : S11.GeometricFan dWin x p) {A O : Set Sph} (hAV : A ⊆ V)
    (hO : ∀ z ∈ closure disc, z ∈ O → F₀ z ∈ V) (i : ℕ) {s₀ t₀ : ℝ} (hs : 0 ≤ s₀) (hst : s₀ < t₀)
    (ht : t₀ ≤ 1) (hA : F '' ((p i).run '' Icc s₀ t₀) ⊆ A) :
    ∃ c : Curve, Foreign dWin p₀ O (closure disc ∩ F₀ ⁻¹' A) c ∧
      F₀ '' c.trace = F '' ((p i).run '' Icc s₀ t₀) ∧
      F₀ c.start = F ((p i).run s₀) ∧ F₀ c.finish = F ((p i).run t₀) := by
  set P := p i with hP
  have hPs := (h.2.2.2.2.1 i).1
  have hPd : P.trace ⊆ closure disc := by
    have := (h.2.2.2.2.1 i).2.2.2; rwa [dWin_sphere] at this
  set q := P.part s₀ t₀ with hq
  have hqt : q.trace = P.run '' Icc s₀ t₀ := N15_1.trace_part _ hs hst.le ht
  have hqd : q.trace ⊆ closure disc := hqt ▸ (image_mono (Icc_subset_Icc hs ht)).trans hPd
  have hqV : F '' q.trace ⊆ V := hqt ▸ hA.trans hAV
  let G := change F F₀
  have ag' := ag.symm
  have hG : ContinuousOn G q.trace := change_cont hF₀ hF ag' hV hqd hqV
  have hGi : InjOn G q.trace := change_inj hF₀ hF ag' hV hqd hqV
  have hK : IsCompact q.trace := isCompact_Icc.image (continuous_run q)
  have hqs : q.Simple := N4_5B.simple_part hPs hs hst ht
  have hsp : ∀ z ∈ q.trace, G z ∈ closure disc ∧ F₀ (G z) = F z := fun z hz =>
    change_spec hF₀ hF ag' hV (hqd hz) (hqV (mem_image_of_mem _ hz))
  set c := q.map G with hc
  have hct : c.trace = G '' q.trace := N4_1.trace_map_compact hK subset_rfl hG
  have hcs : c.Simple := N9_3Fin.simple_map' hK hqs subset_rfl hG hGi
  have hcd : c.trace ⊆ closure disc := by
    rw [hct]; rintro _ ⟨z, hz, rfl⟩; exact (hsp z hz).1
  have hcF : F₀ '' c.trace = F '' q.trace := by
    rw [hct, image_image]; exact image_congr fun z hz => (hsp z hz).2
  have hcV : F₀ '' c.trace ⊆ V := hcF.trans_subset hqV
  let H := change F₀ F
  have hHs : ∀ z ∈ c.trace, H z ∈ closure disc ∧ F (H z) = F₀ z := fun z hz =>
    change_spec hF hF₀ ag hV (hcd hz) (hcV (mem_image_of_mem _ hz))
  have hHG : ∀ w ∈ q.trace, H (G w) = w := fun w hw => by
    have h1 : G w ∈ c.trace := hct ▸ mem_image_of_mem _ hw
    exact hF.inj (hHs _ h1).1 (hqd hw) ((hHs _ h1).2.trans (hsp w hw).2)
  have hHq : ∀ z ∈ c.trace, H z ∈ q.trace := fun z hz => by
    rw [hct] at hz; obtain ⟨w, hw, rfl⟩ := hz; rw [hHG w hw]; exact hw
  have hqP : q.trace ⊆ P.trace := hqt ▸ image_mono (Icc_subset_Icc hs ht)
  have hcst : c.start = G q.start := N62_6Fin.start_map' hG
  have hcfi : c.finish = G q.finish := N62_6Fin.finish_map' hG
  have q0 : q.start ∈ q.trace := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have q1 : q.finish ∈ q.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have e0 : q.start = P.run s₀ := N31_6.start_part P s₀ t₀
  have e1 : q.finish = P.run t₀ := N31_6.finish_part P s₀ t₀
  have hmem : ∀ u ∈ Icc (0:ℝ) 1, c.run u ∈ c.trace := fun u hu => mem_image_of_mem _ hu
  -- the clock
  obtain ⟨φ, hφ⟩ := N59_1Fin.exists_param hPs (γ := fun u => H (c.run u)) (a := s₀) (b := t₀)
    ((change_cont hF hF₀ ag hV hcd hcV).comp (continuous_run c).continuousOn hmem)
    (fun u hu v hv e => hcs hu hv (change_inj hF hF₀ ag hV hcd hcV (hmem u hu) (hmem v hv) e))
    (fun u hu => hqP (hHq _ (hmem u hu))) ⟨hs, hst.le.trans ht⟩ ⟨hs.trans hst.le, ht⟩ hst.le
    (by show H c.start = _; rw [hcst, hHG _ q0, e0])
    (by show H c.finish = _; rw [hcfi, hHG _ q1, e1])
  have hφI : ∀ u ∈ Icc (0:ℝ) 1, φ u ∈ Icc s₀ t₀ := fun u hu => by
    have := hφ.maps le_rfl zero_le_one le_rfl
    rw [hφ.zero, hφ.one] at this
    exact this ▸ mem_image_of_mem _ hu
  have hsub : Icc s₀ t₀ ⊆ unitInterval := Icc_subset_Icc hs ht
  -- times of the path between two times of c
  have back : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∀ r ∈ Ioo (φ s) (φ t),
      ∃ u ∈ Ioo s t, P.run r = H (c.run u) := by
    intro s t h0 h1 h2 r hr
    have is : s ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le.trans h2⟩
    have it : t ∈ Icc (0:ℝ) 1 := ⟨h0.trans h1.le, h2⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surj ⟨(hφI s is).1.trans hr.1.le, hr.2.le.trans (hφI t it).2⟩
    exact ⟨u, ⟨(hφ.mono.lt_iff_lt is hu).1 hr.1, (hφ.mono.lt_iff_lt hu it).1 hr.2⟩, hφ.run u hu⟩
  have inn : ∀ z ∈ c.trace, (z ∈ disc ↔ H z ∈ disc) := fun z hz =>
    same_interior hF hF₀ ag (hcd hz) (hHs z hz).1 (hHs z hz).2.symm (hcV (mem_image_of_mem _ hz))
  have hO1 : IsOpen (onSphere dWin) := by rw [dWin_sphere]; exact disc_open
  refine ⟨c, ⟨hcs, by rw [dWin_sphere]; exact hcd, fun z hz => ⟨hcd hz, ?_⟩, ?_, ?_, ?_⟩,
    hcF.trans (by rw [hqt]), ?_, ?_⟩
  · have : F₀ z ∈ F '' q.trace := hcF ▸ mem_image_of_mem _ hz
    rw [hqt] at this
    exact hA this
  · intro r hr hrU
    have hz := hmem r hr
    rw [dWin_sphere] at hrU
    have h1 := (inn _ hz).1 hrU
    rw [← hφ.run r hr] at h1
    obtain ⟨g, hg, hgz⟩ := exists_excursion hO1 hPs ((h.2.2.2.2.1 i).2.1 ▸ h.1)
      (h.2.2.2.2.1 i).2.2.1 (h.2.2.2.2.1 i).2.2.2 (hsub (hφI r hr)) (by rw [dWin_sphere]; exact h1)
    rw [hφ.run r hr] at hgz
    exact same_fan hF₀ ag (fan_in h₀) (hcd hz) (hHs _ hz).2.symm (hcV (mem_image_of_mem _ hz))
      ⟨g, ⟨i, hg⟩, hgz⟩
  · intro g hg hgO s t r₁ r₂ h0 h1 h2 h3 h4 hr₁ hr₂
    have hgc := exc_closure h₀ hg
    have hgV : F₀ '' g.trace ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩; exact hO z (hgc hz) (hgO hz)
    obtain ⟨g', hg', hgg⟩ := common_crosscut hF hF₀ ag hV h₀ h hg hgV
    obtain ⟨j, u, v, hu, huv, hv, eg, -⟩ := id hg'
    have i1 : r₁ ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have i2 : r₂ ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have is : s ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
    have it : t ∈ Icc (0:ℝ) 1 := ⟨by linarith, h4⟩
    have hit : ∀ r ∈ Icc (0:ℝ) 1, c.run r ∈ g.trace → P.run (φ r) ∈ ((p j).part u v).trace :=
      fun r hr hrg => by
        rw [← eg, ← hgg, hφ.run r hr]; exact mem_image_of_mem _ hrg
    obtain ⟨r', hr', hro⟩ := two_visits hPs (h.2.2.2.2.1 j).1
      (fun r hr q hq e => common_prefix_eq hPs (h.2.2.2.2.1 j).1 (h.2.2.2.2.2.1 i j) hr hq e)
      hu huv hv (hsub (hφI s is)).1 (hφ.mono is i1 h1) (hφ.mono i1 i2 h2) (hφ.mono i2 it h3)
      (hsub (hφI t it)).2 (hit r₁ i1 hr₁) (hit r₂ i2 hr₂)
    obtain ⟨r, hr, e⟩ := back s t h0 (h1.trans (h2.trans h3)) h4 r' hr'
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨h0.trans hr.1.le, hr.2.le.trans h4⟩
    rw [e, ← eg] at hro
    refine ⟨r, hr, ?_⟩
    have h5 : H (c.run r) ∈ change F₀ F '' g.trace := hgg ▸ image_mono Ioo_subset_Icc_self hro
    obtain ⟨z, hz, hzr⟩ := h5
    have h6 : z = c.run r := hF₀.inj (hgc hz) (hcd (hmem r hrI)) (by
      have k1 := (change_spec hF hF₀ ag hV (hgc hz) (hgV (mem_image_of_mem _ hz))).2
      rw [← k1, hzr]; exact (hHs _ (hmem r hrI)).2)
    have h7 : c.run r ∈ disc := (inn _ (hmem r hrI)).2 (fan_in h ⟨g', hg', hro⟩)
    exact mem_open h₀ hg (h6 ▸ hz) (by rw [dWin_sphere]; exact h7)
  · intro s t h0 h1 h2
    have is : s ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le.trans h2⟩
    have it : t ∈ Icc (0:ℝ) 1 := ⟨h0.trans h1.le, h2⟩
    obtain ⟨r', hr', hrd⟩ := h.2.2.2.2.2.2.2 i (φ s) (φ t) (hsub (hφI s is)).1
      (hφ.mono is it h1) (hsub (hφI t it)).2
    obtain ⟨r, hr, e⟩ := back s t h0 h1 h2 r' hr'
    have hz := hmem r ⟨h0.trans hr.1.le, hr.2.le.trans h2⟩
    refine ⟨r, hr, ?_⟩
    rw [dWin_sphere] at hrd ⊢
    exact (inn _ hz).2 (e ▸ hrd)
  · rw [hcst, (hsp _ q0).2, e0]
  · rw [hcfi, (hsp _ q1).2, e1]

end CriticalFK.P227
#print axioms CriticalFK.P227.foreign_passage
