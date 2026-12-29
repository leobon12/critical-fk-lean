import CriticalFK.P373March

/-! P373: U9.shortcut-charge. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17 CriticalFK.P366

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W} {ω : Ω}
  {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O}
  {u : ℕ → ℕ} {w : (j : ℕ) → W (u j)} {x y : O} {B : ℝ≥0}

/-- Raw cost of the edges from `p` to `q`. -/
def kap (E : PassageData Ω O W) (j p q : ℕ) : ℝ := ((q - p : ℕ) : ℝ) / E.denominator j

theorem kap_add {j p q r : ℕ} (h1 : p ≤ q) (h2 : q ≤ r) :
    kap E j p r = kap E j p q + kap E j q r := by
  unfold kap
  rw [← add_div]
  congr 1
  exact_mod_cast (by omega : r - p = q - p + (r - q))

theorem kap_nonneg (hpu : E.PositiveUnits) (j p q : ℕ) : 0 ≤ kap E j p q :=
  div_nonneg (Nat.cast_nonneg _) (hpu j).le

/-- Reference charge of the vertices `p`, `q`, in lower units. -/
def ref (E : PassageData Ω O W) (ω : Ω) (D : P02.Distance O) (c : ℝ≥0) (j : ℕ) (v : W j)
    (p q : ℕ) : ℝ := ((c : ℝ≥0∞) * D (E.vertex ω j v p, E.vertex ω j v q)).toReal

/-- One cover, one walk far along the sequence: one chain for both charges. -/
theorem fixed_cover (hE : OrderedWalkLaws E) (hpu : E.PositiveUnits)
    (hD : P02.IsLocalLengthMetric D) (hmesh : VanishingEdgeMesh E ω)
    (hA : ClosedAttainability E ω)
    (hg : g.Valid) (hgo : g.outer + 2 * g.clearance < g.enlargement)
    {d δ a b ξ δ₁ : ℝ} {c c₂ c₁ : ℝ≥0} (hd : 0 < d) (hδ : 0 < δ)
    (hdδ : d + δ < (g.outer - g.inner) / 100) (hb : 0 < b) (hcc : c < c₂)
    (hcc' : c₂ < c₁) (hδ₁0 : 0 < δ₁) (hδ₁ : δ₁ < ((c₂ : ℝ) - c) * a) (hlow : LowerAt E D c ω)
    {S : Finset S15.Shell} {r : ℝ} (hcov : AbsenceCover E ω D g K S r d δ a b ξ c₁)
    (hP : Protected E ω u w K x y) (hB : ∀ᶠ j in atTop, E.cost ω (u j) (w j) ≤ B)
    {ε ρ : ℝ} (hε : 0 < ε)
    (hρx : ∀ z : O, dist z x < ρ → D (x, z) ≤ ENNReal.ofReal ε)
    (hρy : ∀ z : O, dist z y < ρ → D (y, z) ≤ ENNReal.ofReal ε)
    (hr : (2 * (g.outer + 2 * g.clearance) + 1) * r < ρ) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ l : List S, D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + 2 * ε) ∧
      δ₁ * wsum ξ l - l.length * (2 * η) - η ≤ kap E (u n) 0 (E.edges ω (u n) (w n)) -
        ref E ω D c (u n) (w n) 0 (E.edges ω (u n) (w n)) ∧
      c₂ * a * wsum ξ l - l.length * (2 * η) - η ≤ kap E (u n) 0 (E.edges ω (u n) (w n)) := by
  classical
  have e6 := lower_uniform hE hpu hlow hP hB hη
  have e7 : ∀ᶠ n in atTop, ∀ s ∈ S, _ := (Filter.eventually_all_finset S).2 fun s hs =>
    strict_step hE hpu hmesh hA hg (hcov.1.2 s hs).1 (hcov.1.2 s hs).2.2 hd hδ hdδ hcc hcc'
      hδ₁0 hδ₁ (hcov.2 s hs).2.1 (hcov.2 s hs).2.2 hP hB
  obtain ⟨hu, -, hx, hy, hav, h0, h1, hV⟩ := hP
  obtain ⟨⟨hhole, hrad⟩, htest⟩ := hcov
  obtain ⟨hc, hci, hio, hoe, -⟩ := id hg
  obtain ⟨s₀, hs₀, hxs₀⟩ := hhole x hx
  have hrpos : 0 < r := (hrad s₀ hs₀).1.trans_le (hrad s₀ hs₀).2.1
  have hA' : 0 < g.outer + 2 * g.clearance := by linarith
  have hatt : ∀ s ∈ S, att g s ≤ (g.outer + 2 * g.clearance) * r := fun s hs =>
    mul_le_mul_of_nonneg_left (hrad s hs).2.1 hA'.le
  have hopen : ∀ s, IsOpen (hole (O := O) g s) := fun s =>
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hinner : ∀ s ∈ S, (g.inner - g.clearance) * s.radius ≤ att g s := fun s hs =>
    mul_le_mul_of_nonneg_right (by linarith) (hrad s hs).1.le
  obtain ⟨m, hm0, hm⟩ := positive_floor ⟨s₀, hs₀⟩ (f := fun s => g.clearance * s.radius)
    (fun s hs => mul_pos hc (hrad s hs).1)
  have e1 := hu.tendsto_atTop.eventually (hmesh m hm0)
  have e3 := hV (⋃ s ∈ S, hole g s) (isOpen_biUnion fun s _ => hopen s)
    (fun z hz => by obtain ⟨s, hs, h⟩ := hhole z hz; exact mem_biUnion hs h)
  have e4 := h0.eventually ((hopen s₀).mem_nhds hxs₀)
  have e5 := h1.eventually (Metric.ball_mem_nhds y hrpos)
  let F : ℂ → ℝ≥0∞ := fun z => if h : z ∈ (O : Set ℂ) then D (x, ⟨z, h⟩) else 0
  have hF : ∀ z (h : z ∈ (O : Set ℂ)), F z = D (x, ⟨z, h⟩) := fun z h => dite_eq_left h
  have hin : ∀ s ∈ S, ∀ p : ℂ, dist p s.center = att g s → p ∈ (O : Set ℂ) := fun s hs p hp =>
    (hrad s hs).2.2 (by
      rw [Metric.mem_closedBall, hp]
      exact mul_le_mul_of_nonneg_right hgo.le (hrad s hs).1.le)
  have he : ∀ s ∈ S, x.1 ∈ Metric.closedBall s.center (att g s) →
      ∀ p, dist p s.center = att g s → F p ≤ ENNReal.ofReal ε := by
    intro s hs hxs p hp
    rw [hF p (hin s hs p hp)]
    refine hρx _ ?_
    have t1 := dist_triangle_right p x.1 s.center
    have t2 : dist x.1 s.center ≤ att g s := hxs
    have t3 := hatt s hs
    change dist p x.1 < ρ
    linarith
  have hW : ∀ s ∈ S, ∀ p q, dist p s.center = att g s → dist q s.center = att g s →
      F p ≤ F q + ENNReal.ofReal (b * S18.weight ξ s.label) := by
    intro s hs p q hp hq
    rw [hF p (hin s hs p hp), hF q (hin s hs q hq)]
    exact (hD.metric.2.2.2 _ ⟨q, hin s hs q hq⟩ _).trans (add_le_add le_rfl
      ((dist_le_internal D _ _ _).trans
        ((htest s hs).1 ⟨q, hin s hs q hq⟩ hq ⟨p, hin s hs p hp⟩ hp)))
  filter_upwards [e1, e3, e4, e5, e6, e7] with n i1 i3 i4 i5 i6 i7
  have hlaws := hE.1 ω (u n) (w n) (hav n)
  let N := E.edges ω (u n) (w n)
  have hcost : ∀ p q, p ≤ q → q ≤ N → E.cost ω (u n) (E.part (u n) (w n) p q) =
      ENNReal.ofReal (kap E (u n) p q) := fun p q hpq hq => by
    rw [PassageData.cost, (hlaws.2.2.1 p q hpq hq).2.1]; rfl
  let t : ℕ → ℕ → ℝ≥0∞ := fun p q =>
    (c : ℝ≥0∞) * D (E.vertex ω (u n) (w n) p, E.vertex ω (u n) (w n) q)
  have ht : ∀ p q, p ≤ q → q ≤ N → t p q ≤ ENNReal.ofReal (kap E (u n) p q + η) := by
    intro p q hpq hq
    have := i6 p q hpq hq
    rw [hcost p q hpq hq] at this
    rw [ENNReal.ofReal_add (kap_nonneg hpu _ _ _) η.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact this
  have htt : ∀ p q, p ≤ q → q ≤ N → t p q ≠ ∞ := fun p q hpq hq =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht p q hpq hq)
  have hrf : ∀ p q, p ≤ q → q ≤ N →
      ref E ω D c (u n) (w n) p q ≤ kap E (u n) p q + η := fun p q hpq hq =>
    ENNReal.toReal_le_of_le_ofReal (add_nonneg (kap_nonneg hpu _ _ _) η.coe_nonneg) (ht p q hpq hq)
  have htri : ∀ p q r, p ≤ q → q ≤ r → r ≤ N → ref E ω D c (u n) (w n) p r ≤
      ref E ω D c (u n) (w n) p q + ref E ω D c (u n) (w n) q r := by
    intro p q r hpq hqr hr
    have h1 := htt p q hpq (hqr.trans hr)
    have h2 := htt q r hqr hr
    rw [ref, ref, ref, ← ENNReal.toReal_add h1 h2]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) ?_
    rw [← mul_add]
    exact mul_le_mul' le_rfl (hD.metric.2.2.2 _ _ _)
  let Φ : Bool → ℕ → ℝ := fun i p => cond i
    (kap E (u n) p N - ref E ω D c (u n) (w n) p N) (kap E (u n) p N)
  let ch : Bool → S15.Shell → ℝ := fun i s => cond i
    (δ₁ * S18.weight ξ s.label - 2 * η) (c₂ * a * S18.weight ξ s.label - 2 * η)
  have hη0 : (0 : ℝ) ≤ η := η.coe_nonneg
  have hfin : ∀ i p, p ≤ N → -(η : ℝ) ≤ Φ i p := by
    intro i p hp
    cases i
    · change -(η : ℝ) ≤ kap E (u n) p N
      linarith [kap_nonneg hpu (u n) p N]
    · change -(η : ℝ) ≤ kap E (u n) p N - ref E ω D c (u n) (w n) p N
      linarith [hrf p N hp le_rfl]
  have hstep : ∀ i, ∀ s ∈ S, ∀ p q, p ≤ q → q ≤ N →
      dist (E.vertex ω (u n) (w n) p).1 s.center ≤ g.inner * s.radius →
      g.outer * s.radius ≤ dist (E.vertex ω (u n) (w n) q).1 s.center →
      ch i s ≤ Φ i p - Φ i q := by
    intro i s hs p q hpq hq hp' hq'
    obtain ⟨a', b', j1, j2, j3, j4, j5⟩ := i7 s hs p q hpq hq hp' hq'
    rw [hcost a' b' j2 (j3.trans hq)] at j4 j5
    have k1 := kap_add (E := E) (j := u n) j1 (j2.trans (j3.trans hq))
    have k2 := kap_add (E := E) (j := u n) j2 (j3.trans hq)
    have k3 := kap_add (E := E) (j := u n) j3 hq
    have n1 := kap_nonneg hpu (u n) p a'
    have n2 := kap_nonneg hpu (u n) a' b'
    have n3 := kap_nonneg hpu (u n) b' q
    cases i
    · change c₂ * a * S18.weight ξ s.label - 2 * η ≤ kap E (u n) p N - kap E (u n) q N
      have := (ENNReal.ofReal_le_ofReal_iff n2).1 j5
      linarith
    · change δ₁ * S18.weight ξ s.label - 2 * η ≤
        (kap E (u n) p N - ref E ω D c (u n) (w n) p N) -
          (kap E (u n) q N - ref E ω D c (u n) (w n) q N)
      have hw0 := (mul_pos hδ₁0 (weight_pos' ξ s.label)).le
      have j6 : δ₁ * S18.weight ξ s.label + ref E ω D c (u n) (w n) a' b' ≤ kap E (u n) a' b' := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top j4
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (htt a' b' j2 (j3.trans hq)),
          ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal n2] at h1
        exact h1
      have m1 := htri p a' N j1 (j2.trans (j3.trans hq)) le_rfl
      have m2 := htri a' b' N j2 (j3.trans hq) le_rfl
      have m3 := htri b' q N j3 hq le_rfl
      have m4 := hrf p a' j1 (j2.trans (j3.trans hq))
      have m5 := hrf b' q j3 hq
      linarith
  have hholes : ∀ p ≤ N, ∃ s ∈ S, E.vertex ω (u n) (w n) p ∈ hole g s := by
    intro p hp
    obtain ⟨-, -, j0, -, js⟩ := hlaws.2.2.1 p p le_rfl hp
    have : E.vertex ω (u n) (w n) p ∈ ⋃ s ∈ S, hole g s := i3 (js ⟨0, j0⟩)
    simpa using this
  have hxatt : x.1 ∈ Metric.closedBall s₀.center (att g s₀) := by
    have t : dist x.1 s₀.center < (g.inner - g.clearance) * s₀.radius := hxs₀
    exact t.le.trans (hinner s₀ hs₀)
  obtain ⟨l, s', hs', l1, l2, l3⟩ := march hE hg (hav n) (fun s hs => (hrad s hs).1)
    hholes i1 hm Φ ch hfin hstep he hW _ 0 rfl (Nat.zero_le _) s₀ hs₀ (by rw [hlaws.1]; exact i4)
    _ le_rfl (inv_start hxatt)
  refine ⟨l, ?_, ?_, ?_⟩
  rotate_left
  · have := l3 true
    change (l.map fun t => δ₁ * S18.weight ξ t.1.label - 2 * η).sum - η ≤ _ at this
    rw [charge_sum] at this; exact this
  · have := l3 false
    change (l.map fun t => c₂ * a * S18.weight ξ t.1.label - 2 * η).sum - η ≤ _ at this
    rw [charge_sum] at this; exact this
  rw [ofReal_wsum hb.le] at l2
  have hW0 : 0 ≤ b * wsum ξ l := mul_nonneg hb.le (wsum_nonneg ξ l)
  rw [hlaws.2.1] at l1
  have i5' : dist (E.draw ω (u n) (w n) 1).1 y.1 < r := i5
  have hyatt : dist y.1 s'.center < att g s' + r := by
    have := dist_triangle_left y.1 s'.center (E.draw ω (u n) (w n) 1).1
    linarith
  have hatt' := hatt s' hs'
  rcases l2 s'.center (att g s') Subset.rfl with hxs | ⟨q, hq, hq'⟩
  · refine (hρx y ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have t1 := dist_triangle_right y.1 x.1 s'.center
    have t2 : dist x.1 s'.center ≤ att g s' := hxs
    change dist y.1 x.1 < ρ
    linarith
  · have hqO := hin s' hs' q hq
    rw [hF q hqO] at hq'
    have hyq : D (y, ⟨q, hqO⟩) ≤ ENNReal.ofReal ε := by
      refine hρy _ ?_
      have t1 := dist_triangle_right q y.1 s'.center
      change dist q y.1 < ρ
      linarith
    rw [hD.metric.2.2.1] at hyq
    calc D (x, y) ≤ _ := hD.metric.2.2.2 x ⟨q, hqO⟩ y
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (b * wsum ξ l) + ENNReal.ofReal ε := add_le_add hq' hyq
      _ = ENNReal.ofReal (b * wsum ξ l + 2 * ε) := by
        rw [← ENNReal.ofReal_add hε.le hW0, ← ENNReal.ofReal_add (by linarith) hε.le]
        congr 1; ring

end CriticalFK.P373
