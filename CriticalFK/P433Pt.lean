import CriticalFK.P433Cls

/-! P433, part Q: along the redrawn samples the two tests come together. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

/-- The distance of two values. -/
def dst (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

theorem dst_le (a b : ℝ≥0∞) : a ≤ b + dst a b ∧ b ≤ a + dst a b := by
  constructor
  · unfold dst; rw [← add_assoc]; exact le_add_tsub.trans le_self_add
  · unfold dst; rw [add_comm (a - b), ← add_assoc]; exact le_add_tsub.trans le_self_add

theorem dst_bd {a b B : ℝ≥0∞} (ha : a ≤ B) (hb : b ≤ B) : dst a b ≤ 2 * B := by
  rw [two_mul]; exact add_le_add (tsub_le_self.trans ha) (tsub_le_self.trans hb)

theorem dst_tend {f h : ℕ → ℝ≥0∞} {v : ℝ≥0∞} (hv : v ≠ ⊤) (hf : Tendsto f atTop (𝓝 v)) (hh : Tendsto h atTop (𝓝 v)) :
    Tendsto (fun n => dst (f n) (h n)) atTop (𝓝 0) := by
  have h1 := (ENNReal.Tendsto.sub hf hh (Or.inl hv)).add (ENNReal.Tendsto.sub hh hf (Or.inl hv))
  rw [tsub_self, add_zero] at h1; exact h1

/-- Subsequences of parameters. -/
def Sq.sub {g : ℝ} (S : Sq g) (φ : ℕ → ℕ) (h : Tendsto φ atTop atTop) : Sq g :=
  ⟨S.η ∘ φ, S.l ∘ φ, fun n => S.H (φ n), fun n => S.mem _, S.two.comp h, fun n => S.l0 _, S.lz.comp h⟩

theorem Cv.sub {u d : ℕ → ℝ} {c₀ : ℝ} {ω : S04.StripNoise} (C : Cv u d c₀ ω) {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : Cv (u ∘ φ) (d ∘ φ) c₀ ω :=
  ⟨C.dif, C.arf, fun n => C.lnf _, fun n => C.aref _, C.ln.comp h, C.ar.comp h, fun ψ => (C.fld ψ).comp h⟩

variable {g : ℝ} {c : Cpl} {S : Sq g} {x M' : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

theorem er_parts {n : ℕ} {r : TwoSided × Om} : er1 c S x M' n r ≤ er c S x M' n r ∧ er2 c S x M' n r ≤ er c S x M' n r ∧ er3 c S x M' n r ≤ er c S x M' n r ∧
    er4 c S x M' n r ≤ er c S x M' n r ∧ er5 c S x n r ≤ er c S x M' n r ∧ er6 c S x n r ≤ er c S x M' n r := by
  unfold er
  generalize er1 c S x M' n r = a₁; generalize er2 c S x M' n r = a₂; generalize er3 c S x M' n r = a₃
  generalize er4 c S x M' n r = a₄; generalize er5 c S x n r = a₅; generalize er6 c S x n r = a₆
  have e : ∀ {u v w : ℝ≥0∞}, w = u + v → u ≤ w := fun h => h ▸ le_self_add
  exact ⟨e (v := a₂ + a₃ + a₄ + a₅ + a₆) (by ring), e (v := a₁ + a₃ + a₄ + a₅ + a₆) (by ring), e (v := a₁ + a₂ + a₄ + a₅ + a₆) (by ring),
    e (v := a₁ + a₂ + a₃ + a₅ + a₆) (by ring), e (v := a₁ + a₂ + a₃ + a₄ + a₆) (by ring), e (v := a₁ + a₂ + a₃ + a₄ + a₅) (by ring)⟩

/-- The height. -/
def mm (c : Cpl) (S : Sq g) (M' : ℝ) (n : ℕ) (r : TwoSided × Om) : ℝ := M' + c.xi (S.η n) (1 / S.η n) r.2

/-- The distance of the two tests. -/
def Dt (c : Cpl) (S : Sq g) (x M' : ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (n : ℕ) (r : TwoSided × Om) : ℝ≥0∞ :=
  dst (thE χ G (S.η n) (c.k (S.H n) (1 / S.η n) (S.l n) x M' r)) (thB χ G (S.η n) (c.kB (S.H n) (1 / S.η n) (S.l n) x M' r))

theorem pt0 (hg : 3 / 2 ≤ g) (hx : 0 < x) (hχ : Continuous χ) (hG : Continuous G) (fχ : ∀ p, χ p ≠ ⊤) (fG : ∀ y, G y ≠ ⊤) {ω : S04.StripNoise} {r : ℕ → TwoSided × Om}
    (e : ∀ n, c.om (S.H n) (S.l n) x M' c.Y' (r n) = ω) (C : Cv S.η (fun n => dDr (S.η n)) 0 ω) (F : ∀ n, Fx c (S.H n) (1 / S.η n) (S.l n) x M' (r n))
    (he : Tendsto (fun n => er c S x M' n (r n)) atTop (𝓝 0)) (hf : ∀ n, er c S x M' n (r n) < ⊤) {K m₀ : ℝ}
    (hK : ∀ n, |c.xi (S.η n) (1 / S.η n) (r n).2| ≤ K) (hm : Tendsto (fun n => mm c S M' n (r n)) atTop (𝓝 m₀)) :
    Tendsto (fun n => Dt c S x M' χ G n (r n)) atTop (𝓝 0) := by
  have m32 : ∀ n, S.η n ∈ Ioo (3 / 2 : ℝ) 2 := fun n => ⟨hg.trans_lt (S.mem n).1, (S.mem n).2⟩
  have m0 : ∀ n, S.η n ∈ Ioo (0 : ℝ) 2 := fun n => ⟨by linarith [(m32 n).1], (m32 n).2⟩
  have B : Bd S.η (fun n => dDr (S.η n)) (fun n => mm c S M' n (r n)) m₀ ω := by
    refine ⟨m32, S.two, C, fun n => ?_, hm⟩
    rw [← e n]
    exact ⟨(rd_edge (m0 n) ((F n).cts _) (F n).lY').1, (rd_area (m0 n) ((F n).cts _) (F n).lY').1⟩
  have ek : ∀ n, c.kB (S.H n) (1 / S.η n) (S.l n) x M' (r n) = kp S.η (fun n => dDr (S.η n)) (fun n => mm c S M' n (r n)) ω n := fun n => by
    unfold kp; rw [← e n]; rfl
  have fin : Ob χ G m₀ ω ≠ ⊤ := ENNReal.mul_ne_top (fχ _) (fG _)
  have part : ∀ {f : ℕ → ℝ≥0∞}, (∀ n, f n ≤ er c S x M' n (r n)) → Tendsto f atTop (𝓝 0) := fun hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) hf
  have p1 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).1
  have p2 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).2.1
  have p3 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).2.2.1
  have p4 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).2.2.2.1
  have p5 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).2.2.2.2.1
  have p6 := part fun n => (er_parts (c := c) (S := S) (x := x) (M' := M') (n := n) (r := r n)).2.2.2.2.2
  have q2 : Tendsto (fun n => Real.exp (-(La c S x M' n (r n) / 2))) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp p2).congr fun n => ?_
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hR : Tendsto (fun n => Real.exp (La c S x M' n (r n) / 2)) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨q2, Eventually.of_forall fun n => Real.exp_pos _⟩)).congr fun n => ?_
    simp [Real.exp_neg]
  have hs : Tendsto (fun n => sn c S x M' n (r n)) atTop (𝓝 0) := by
    simpa [sn] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp p1).add (q2.const_mul 4)
  choose w hw using fun n => (F n).close (m32 n) (er_parts.1.trans_lt (hf n)).ne
  simp only [ek] at hw
  have tl := fun n => (F n).tails (m32 n) hx (hK n)
  have t1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul p3 (Or.inr ENNReal.ofReal_ne_top)).add p5) (fun _ => zero_le) fun n => (tl n).1
  have t2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.Tendsto.const_mul p4 (Or.inr ENNReal.ofReal_ne_top)).add p6) (fun _ => zero_le) fun n => (tl n).2
  have h1 := B.tag hχ hG fχ fG hw hR hs t1 t2
  have h2 := B.obs hχ hG fχ fG
  refine (dst_tend fin h1 h2).congr fun n => ?_
  unfold Dt; rw [ek]; rfl

/-- The same without convergence of the heights. -/
theorem pt (hg : 3 / 2 ≤ g) (hx : 0 < x) (hχ : Continuous χ) (hG : Continuous G) (fχ : ∀ p, χ p ≠ ⊤) (fG : ∀ y, G y ≠ ⊤) {ω : S04.StripNoise} {r : ℕ → TwoSided × Om}
    (e : ∀ n, c.om (S.H n) (S.l n) x M' c.Y' (r n) = ω) (C : Cv S.η (fun n => dDr (S.η n)) 0 ω)
    (F : ∀ᶠ n in atTop, Fx c (S.H n) (1 / S.η n) (S.l n) x M' (r n)) (he : Tendsto (fun n => er c S x M' n (r n)) atTop (𝓝 0)) (K : ℝ) :
    Tendsto (fun n => {r | |c.xi (S.η n) (1 / S.η n) r.2| ≤ K}.indicator (Dt c S x M' χ G n) (r n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hfr : ∃ᶠ j in atTop, |c.xi (S.η (ns j)) (1 / S.η (ns j)) (r (ns j)).2| ≤ K
  · obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (hfr.and_eventually (hns.eventually (F.and (he.eventually (gt_mem_nhds ENNReal.zero_lt_top)))))
    have hc : ∀ j, mm c S M' (ns (φ j)) (r (ns (φ j))) ∈ Icc (-(|M'| + K)) (|M'| + K) := fun j =>
      abs_le.1 ((abs_add_le _ _).trans (by linarith [(h1 j).1]))
    obtain ⟨m₀, -, ψ, hψ, h2⟩ := isCompact_Icc.tendsto_subseq hc
    have hθ : Tendsto (fun j => ns (φ (ψ j))) atTop atTop := hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    refine ⟨fun j => φ (ψ j), ?_⟩
    have h3 := pt0 (S := S.sub _ hθ) (r := fun j => r (ns (φ (ψ j)))) hg hx hχ hG fχ fG (fun j => e _) (C.sub hθ) (fun j => (h1 (ψ j)).2.1)
      (he.comp hθ) (fun j => (h1 (ψ j)).2.2) (fun j => (h1 (ψ j)).1) h2
    refine h3.congr fun j => ?_
    exact (indicator_of_mem (s := {r : TwoSided × Om | |c.xi (S.η (ns (φ (ψ j)))) (1 / S.η (ns (φ (ψ j)))) r.2| ≤ K}) (h1 (ψ j)).1 _).symm
  · refine ⟨id, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [not_frequently.1 hfr] with j hj
    exact (indicator_of_notMem (s := {r : TwoSided × Om | |c.xi (S.η (ns j)) (1 / S.η (ns j)) r.2| ≤ K}) hj _).symm

end CriticalFK.P433
