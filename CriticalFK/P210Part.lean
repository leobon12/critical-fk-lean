import CriticalFK.P210Split

/-! P210 (Lemma 6.5): two branches from the same source agree up to one time, and then never meet. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {P Q : ℝ → Sph} {s : Side} {a b : ℝ} {D : Set Sph}

/-- An initial piece of one simple path which lies on the other is an initial piece of it. -/
theorem initial (hP : Continuous P) (hQ : Continuous Q) (hPi : InjOn P (Icc 0 1)) (hQi : InjOn Q (Icc 0 1)) (h0 : P 0 = Q 0) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : P '' Icc 0 r ⊆ Q '' Icc 0 1) : ∃ q ∈ Icc (0 : ℝ) 1, Q q = P r ∧ P '' Icc 0 r = Q '' Icc 0 q := by
  have he : Topology.IsClosedEmbedding fun u : Icc (0 : ℝ) 1 => Q u :=
    (hQ.comp continuous_subtype_val).isClosedEmbedding fun u v h => Subtype.ext (hQi u.2 v.2 h)
  choose ψ hψ using fun t : Icc (0 : ℝ) r => (by
    obtain ⟨u, hu, e⟩ := hs ⟨t, t.2, rfl⟩
    exact ⟨⟨u, hu⟩, e⟩ : ∃ u : Icc (0 : ℝ) 1, Q u = P t)
  have hc : Continuous ψ := he.isEmbedding.continuous_iff.2 (by
    have : (fun u : Icc (0 : ℝ) 1 => Q u) ∘ ψ = fun t : Icc (0 : ℝ) r => P t := funext hψ
    rw [this]; exact hP.comp continuous_subtype_val)
  have hrr : r ∈ Icc (0 : ℝ) r := ⟨hr.1, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, hr.1⟩
  let φ : ℝ → ℝ := fun t => if h : t ∈ Icc (0 : ℝ) r then ψ ⟨t, h⟩ else 0
  have hφ : ∀ t (h : t ∈ Icc (0 : ℝ) r), φ t = ψ ⟨t, h⟩ := fun t h => dite_eq_left h
  have hφc : ContinuousOn φ (Icc 0 r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) r).domRestrict φ = fun t => (ψ t : ℝ) := funext fun t => hφ t t.2
    rw [this]; exact continuous_subtype_val.comp hc
  have hφQ : ∀ t ∈ Icc (0 : ℝ) r, Q (φ t) = P t ∧ φ t ∈ Icc (0 : ℝ) 1 := fun t ht => by rw [hφ t ht]; exact ⟨hψ _, (ψ _).2⟩
  have hφ0 : φ 0 = 0 := hQi (hφQ 0 h00).2 ⟨le_rfl, zero_le_one⟩ ((hφQ 0 h00).1.trans h0)
  have hφi : InjOn φ (Icc 0 r) := fun t ht u hu e => hPi ⟨ht.1, ht.2.trans hr.2⟩ ⟨hu.1, hu.2.trans hr.2⟩ (by rw [← (hφQ t ht).1, ← (hφQ u hu).1, e])
  refine ⟨φ r, (hφQ r hrr).2, (hφQ r hrr).1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨φ t, ⟨(hφQ t ht).2.1, not_lt.1 fun hlt => ?_⟩, (hφQ t ht).1⟩
    obtain ⟨t', ht', e⟩ := intermediate_value_Icc ht.1 (hφc.mono (Icc_subset_Icc le_rfl ht.2)) ⟨hφ0.symm ▸ (hφQ r hrr).2.1, hlt.le⟩
    have := hφi ⟨ht'.1, ht'.2.trans ht.2⟩ hrr e
    have h5 : t = r := le_antisymm ht.2 (this ▸ ht'.2)
    exact absurd hlt (by rw [h5]; exact lt_irrefl _)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hr.1 hφc ⟨hφ0.symm ▸ hq.1, hq.2⟩
    exact ⟨t, ht, by rw [← (hφQ t ht).1, e]⟩

/-- The branch to `y` does not leave `Q` at the entry of the pocket over `y`. -/
theorem no_entry (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) (hD : Pkt Ω K V g x y' Q s a b D) (hyB : y ∈ Bas Ω g x s (Q a) (Q b))
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hrt : r < t) (hoff : ∀ u ∈ Ioo r t, P u ∉ Q '' Icc 0 1) (e : P r = Q a) (hin : P '' Icc 0 r = Q '' Icc 0 a) : False := by
  have haI := hD.icc (t := a) ⟨le_rfl, hD.lt.le⟩
  obtain ⟨q, hq, he⟩ := hD.fst
  have hqI := hD.icc (Ioc_subset_Icc_self hq)
  have h2 := hD.sb
  obtain ⟨m, hm, u, hu, hum⟩ := meets hP hQ he (hQ.ne_x hD.lo haI.2) (hQ.ne_x (hD.lo.trans hq.1) hqI.2) (t := 1) (hP.fin ▸ hP.y_off) (hP.ne_x one_pos le_rfl) (by
    rw [hP.fin]
    have h3 := hyB.2.2.2.1
    have h4 := hyB.2.2.2.2
    have h5 : s.sign * g y < s.sign * g (Q q) := by
      rcases first_end hD hq he with rfl | ⟨-, h⟩
      · exact h4
      · linarith
    cases s <;> simp only [Side.sign] at h3 h5
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  obtain ⟨v, w, hvw, huv, h4, h5⟩ := share hP hQ he hm hu hum
  have hvI := hvw.icc ⟨le_rfl, hvw.lt.le⟩
  have hwI := hvw.icc ⟨hvw.lt.le, le_rfl⟩
  rcases pair_cases h5 (fun e => hq.1.ne (hQ.inj haI hqI e)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e3 : v = r := hP.inj hvI hr (e1.trans e.symm)
    obtain ⟨p, hp⟩ := nonempty_Ioo.2 (lt_min hrt (e3 ▸ hvw.lt : r < w))
    refine hoff p ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩ (image_mono (fun _ hu => he.ioo hu) ?_)
    rw [← h4]; exact ⟨p, ⟨e3 ▸ hp.1, hp.2.trans_le (min_le_right _ _)⟩, rfl⟩
  · have e3 : w = r := hP.inj hwI hr (e2.trans e.symm)
    obtain ⟨p, hp⟩ := nonempty_Ioo.2 hvw.lt
    have h6 : P p ∈ Q '' Icc 0 a := hin ▸ ⟨p, ⟨hvw.pos.trans hp.1.le, e3 ▸ hp.2.le⟩, rfl⟩
    have h7 : P p ∈ Q '' Ioo a q := h4 ▸ mem_image_of_mem _ hp
    obtain ⟨p1, hp1, f1⟩ := h6
    obtain ⟨p2, hp2, f2⟩ := h7
    have := hQ.inj ⟨hp1.1, hp1.2.trans haI.2⟩ (he.ioo hp2) (f1.trans f2.symm)
    linarith [hp1.2, hp2.1]

/-- **Two branches separate once.** -/
theorem split (hP : Br Ω K V g x y P) (hQ : Br Ω K V g x y' Q) (hy : ∀ u ∈ Icc (0 : ℝ) 1, Q u ≠ y) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∃ s a b D, Pkt Ω K V g x y' Q s a b D ∧ P r = Q b ∧ P '' Icc 0 r = Q '' Icc 0 b ∧
      (∀ u ∈ Ioc r 1, P u ∉ Q '' Icc 0 1) ∧ P '' Ioc r 1 ⊆ D ∪ Bas Ω g x s (Q a) (Q b) := by
  have hn : P 1 ∉ Q '' Icc 0 1 := by rintro ⟨u, hu, e⟩; exact hy u hu (e.trans hP.fin)
  obtain ⟨r, r0, r1, rQ, roff, s, a, b, D, hD, hS, hend⟩ := gap_left hP hQ ⟨zero_le_one, le_rfl⟩ hn
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨r0, r1.le⟩
  have haI := hD.icc (t := a) ⟨le_rfl, hD.lt.le⟩
  have hbI := hD.icc (t := b) ⟨hD.lt.le, le_rfl⟩
  have hyB : y ∈ Bas Ω g x s (Q a) (Q b) :=
    (hS ⟨1, ⟨r1, le_rfl⟩, hP.fin⟩).resolve_left fun h => hP.y_off (hD.sub h)
  have hroff' : ∀ u ∈ Ioo r 1, P u ∉ Q '' Icc 0 1 := fun u hu => roff u (Ioo_subset_Ioc_self hu)
  have h00 : P 0 = Q 0 := hP.start.trans hQ.start.symm
  -- a gap before `r` ends at `r`, and both ends of the pocket are its ends
  have key : ∀ w w', 0 ≤ w → w < w' → w' ≤ r → P w' ∈ Q '' Icc 0 1 → P w ∉ Q '' Icc 0 1 →
      ∃ v v', 0 ≤ v ∧ v < w ∧ w < v' ∧ v' ≤ w' ∧ (∀ u ∈ Ioo v v', P u ∉ Q '' Icc 0 1) ∧ ((P v = Q a ∧ P v' = Q b) ∨ (P v = Q b ∧ P v' = Q a)) := by
    intro w w' hw hww hw' hw'Q hwQ
    obtain ⟨v, v', s₁, a₁, b₁, D₁, hG, c1, c2, c3⟩ := gap_inner hP hQ hw hww (hw'.trans r1.le) hwQ hw'Q
    have h1 := gap_base hP hQ hG hy
    obtain ⟨-, f1, f2, -⟩ := hQ.uniq _ _ _ _ _ _ _ _ hG.pkt hD ⟨y, Or.inr h1, Or.inr hyB⟩
    refine ⟨v, v', hG.pos, c1, c2, c3, hG.off, ?_⟩
    rw [← f1, ← f2]; exact hG.ends
  have hall : ∀ w ∈ Icc 0 r, P w ∈ Q '' Icc 0 1 := by
    intro w hw
    by_contra hwQ
    have hwr : w < r := lt_of_le_of_ne hw.2 fun e => hwQ (e ▸ rQ)
    obtain ⟨v, v', c0, c1, c2, c3, coff, cend⟩ := key w r hw.1 hwr le_rfl rQ hwQ
    have hvv := c1.trans c2
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨c0, (hvv.le.trans c3).trans r1.le⟩
    have hv'I : v' ∈ Icc (0 : ℝ) 1 := ⟨c0.trans hvv.le, c3.trans r1.le⟩
    have hrv : r = v' := by
      rcases cend with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hend with e | e
      · have := hP.inj hrI hvI (e.trans e1.symm); linarith
      · exact hP.inj hrI hv'I (e.trans e2.symm)
      · exact hP.inj hrI hv'I (e.trans e2.symm)
      · have := hP.inj hrI hvI (e.trans e1.symm); linarith
    have hvQ : P v ∈ Q '' Icc 0 1 := by
      rcases cend with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact ⟨a, haI, e1.symm⟩
      · exact ⟨b, hbI, e1.symm⟩
    have hbefore : P '' Icc 0 v ⊆ Q '' Icc 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra huQ
      have huv : u < v := lt_of_le_of_ne hu.2 fun e => huQ (e ▸ hvQ)
      obtain ⟨p, p', d0, d1, d2, d3, -, dend⟩ := key u v hu.1 huv (hvv.le.trans c3) hvQ huQ
      have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨d0, by linarith [hvI.2]⟩
      have hp'I : p' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, d3.trans hvI.2⟩
      rcases cend with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases dend with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · have := hP.inj hpI hvI (e3.trans e1.symm); linarith
      · have := hP.inj hpI hv'I (e3.trans e2.symm); linarith
      · have := hP.inj hpI hv'I (e3.trans e2.symm); linarith
      · have := hP.inj hpI hvI (e3.trans e1.symm); linarith
    obtain ⟨q, hq, e3, e4⟩ := initial hP.cont hQ.cont hP.inj hQ.inj h00 hvI hbefore
    rcases cend with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hqa : q = a := hQ.inj hq haI (e3.trans e1)
      exact no_entry hP hQ hD hyB hvI hvv coff e1 (hqa ▸ e4)
    · have hqb : q = b := hQ.inj hq hbI (e3.trans e1)
      have h6 : Q a ∈ P '' Icc 0 v := e4 ▸ ⟨a, ⟨haI.1, hqb ▸ hD.lt.le⟩, rfl⟩
      obtain ⟨u, hu, e5⟩ := h6
      have := hP.inj ⟨hu.1, hu.2.trans hvI.2⟩ hv'I (e5.trans e2.symm)
      linarith [hu.2]
  obtain ⟨q, hq, e3, e4⟩ := initial hP.cont hQ.cont hP.inj hQ.inj h00 hrI (by rintro _ ⟨u, hu, rfl⟩; exact hall u hu)
  rcases hend with e | e
  · exact (no_entry hP hQ hD hyB hrI r1 hroff' e (hQ.inj hq haI (e3.trans e) ▸ e4)).elim
  · exact ⟨r, ⟨r0, r1⟩, s, a, b, D, hD, e, hQ.inj hq hbI (e3.trans e) ▸ e4, roff, hS⟩

end CriticalFK.P210
