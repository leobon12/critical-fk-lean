import CriticalFK.P1588Tree
import CriticalFK.P1193One
import CriticalFK.P658Near
import CriticalFK.P660Caller
import CriticalFK.P661Clauses

/-! P1588: at one good sample of the limit fan the tree of a fresh entry converges, address by address. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1588
open I01 S48
open P661 (GoodSide nodeLim callerNode_tendsto sizeFrom_nonneg)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The limit tree of a fresh entry of length `r` with the mode `m`. -/
def limTree (Φ : FanSpace T Z) (r : ℝ) (m : EntryMode) (z : Z) : S12.PrimaryInput :=
  patchTree m fun a => .inr (nodeLim Φ (Encodable.encode a) r (Φ.rightward z a) z a)

/-- All callers up to depth `d` are near, in some frame. -/
def Seen (Φ : FanSpace T Z) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  0 < ε ∧ ∃ F : Frame x.1, joinedDisk x.1.2 = some F.cap ∧ CallersNear Φ none d ε x F z

theorem seen_mono {Φ : FanSpace T Z} {d : ℕ} {ε δ : ℝ} (h : ε ≤ δ) {x z} (hs : Seen Φ d ε x z) : Seen Φ d δ x z :=
  ⟨hs.1.trans_le h, hs.2.imp fun _ hF => ⟨hF.1, P658.callersNear_mono hs.1 h le_rfl hF.2⟩⟩

/-- A finite caller in its sample. -/
abbrev Pack := Σ k : ℕ, Σ y : FiniteSample k, FanCaller (ST1.representative y.1.1)

/-- Nearness without the places of the cells. -/
def Close (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (ε P unit r : ℝ) (p : Pack) : Prop :=
  CallerNear Φ ε P unit r p.2.1 (fun _ => OnePoint.infty) (fun _ => OnePoint.infty) p.2.2 z a True

section one
variable {Φ : FanSpace T Z} {z : Z} {a : List ℕ} {r : ℝ} {m : EntryMode} {P : ℕ → ℝ}

theorem patch_continuous (m : EntryMode) : Continuous (patch m) := by
  unfold patch
  exact continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_snd))))

theorem close_place {ε P unit r : ℝ} {k : ℕ} {x : FiniteSample k} {place emb} {c : FanCaller (ST1.representative x.1.1)}
    (hε : 0 < ε) (h : CallerNear Φ ε P unit r x place emb c z a True) : Close Φ z a ε P unit r ⟨k, x, c⟩ := by
  obtain ⟨h1, h2, -, h3⟩ := h
  exact ⟨h1, h2, fun p _ => ⟨0, by simp, by rw [dist_self]; exact hε⟩, h3⟩

/-- Change of the units of length and area. -/
theorem close_scale (hP : Tendsto P atTop atTop) (hr : 0 < r) {n : ℕ → ℕ} (hn : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r))
    {p : ℕ → Pack} (H : ∀ ε > 0, ∀ᶠ j in atTop, Close Φ z a ε (n j) (areaUnit (n j)) 1 (p j)) :
    ∀ ε > 0, ∀ᶠ j in atTop, Close Φ z a ε (P j) (pairAreaUnit (P j)) r (p j) := by
  have hn2 : ∀ᶠ j in atTop, 2 ≤ n j := by
    have h1 : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
      refine (hn.pos_mul_atTop hr hP).congr' ?_
      filter_upwards [hP.eventually_gt_atTop 0] with j hj
      exact div_mul_cancel₀ _ hj.ne'
    exact (tendsto_natCast_atTop_iff.1 h1).eventually_ge_atTop 2
  have near : ∀ {f : ℕ → ℝ} {l : ℝ}, (∀ ε > 0, ∀ᶠ j in atTop, |f j - l| < ε) → Tendsto f atTop (𝓝 l) := fun {f l} h =>
    Metric.tendsto_nhds.2 h
  have g1 := (near fun ε hε => (H ε hε).mono fun j h => h.1).mul hn
  have g2 := (near fun ε hε => (H ε hε).mono fun j h => h.2.1).mul (P660.unit_ratio hP hr hn)
  intro ε hε
  filter_upwards [H ε hε, Metric.tendsto_nhds.1 g1 ε hε, Metric.tendsto_nhds.1 g2 ε hε, hn2, hP.eventually_gt_atTop 0]
    with j h h1 h2 h3 h4
  have h5 : (n j : ℝ) ≠ 0 := by positivity
  have h6 : areaUnit (n j) ≠ 0 := by
    have : Real.log (n j) ≠ 0 := (Real.log_pos (by exact_mod_cast h3)).ne'
    have := Real.pi_ne_zero
    unfold areaUnit S03.v
    positivity
  refine ⟨?_, ?_, h.2.2⟩
  · rw [Real.dist_eq] at h1
    convert h1 using 2
    field_simp
  · rw [Real.dist_eq] at h2
    convert h2 using 2
    field_simp

/-- The node limit; at the root the coin of the loop around the disk is replaced by the mode. -/
theorem node_conv (h0 : Φ.start = none) (hP : Tendsto P atTop atTop) (hr : 0 < r) (hg : GoodSide Φ z) (m : EntryMode)
    {p : ℕ → Pack} (H : ∀ ε > 0, ∀ᶠ j in atTop, Close Φ z a ε (P j) (pairAreaUnit (P j)) r (p j)) :
    Tendsto (fun j => patchTree m (fun _ => .inr (callerNode (p j).2.1 (p j).2.2 (Encodable.encode a) (P j) (pairAreaUnit (P j)))) a)
      atTop (𝓝 (limTree Φ r m z a)) := by
  have hs : 0 ≤ r * Φ.size z a := mul_nonneg hr.le (sizeFrom_nonneg Φ _ _ _)
  by_cases ha : a = []
  · subst ha
    simp only [limTree, patchTree, ite_true, Sum.map_inr]
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨b, ms, hms, hb⟩ : ∃ b : Bool, ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ j, callerDirection (p (ns (ms j))).2.1 (p (ns (ms j))).2.2 = b := by
      by_cases hf : ∃ᶠ j in atTop, callerDirection (p (ns j)).2.1 (p (ns j)).2.2 = true
      · obtain ⟨ms, h1, h2⟩ := extraction_of_frequently_atTop hf
        exact ⟨true, ms, h1, h2⟩
      · obtain ⟨ms, h1, h2⟩ := extraction_of_frequently_atTop (not_frequently.1 hf).frequently
        exact ⟨false, ms, h1, fun j => by simpa using h2 j⟩
    refine ⟨ms, ?_⟩
    have ht : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
    have h1 := callerNode_tendsto (place := fun _ _ => OnePoint.infty) (emb := fun _ => OnePoint.infty)
      (unit := fun j => pairAreaUnit (P (ns (ms j)))) (x := fun j => (p (ns (ms j))).2.1) (c := fun j => (p (ns (ms j))).2.2) h0 (hP.comp ht) hs
      (hg.regular []) hg.marks (Encodable.encode ([] : List ℕ)) (.of_forall hb) fun ε hε => ht.eventually (H ε hε)
    exact (continuous_inr.tendsto (patch m (nodeLim Φ _ r b z []))).comp (((patch_continuous m).tendsto _).comp h1)
  · simp only [limTree, patchTree, ha, ite_false]
    exact (continuous_inr.tendsto _).comp (callerNode_tendsto (place := fun _ _ => OnePoint.infty)
      (emb := fun _ => OnePoint.infty) (unit := fun j => pairAreaUnit (P j)) (x := fun j => (p j).2.1) (c := fun j => (p j).2.2) h0 hP hs
      (hg.regular a) hg.marks (Encodable.encode a) ((H 1 one_pos).mono fun j h => h.2.2.2.2.2.1 ha) H)

/-- **The tree of a fresh entry converges** at every address up to the depth of the coupling. -/
theorem tree_conv (h0 : Φ.start = none) (hP : Tendsto P atTop atTop) (hr : 0 < r) (hg : GoodSide Φ z) (hm : m.1 = true)
    {x : ℕ → FanInput} (hn : Tendsto (fun j => ((x j).1.1 : ℝ) / P j) atTop (𝓝 r)) {d : ℕ}
    (H : ∀ ε > 0, ∀ᶠ j in atTop, Seen Φ d ε (x j) z) (ha : a.length < d) :
    Tendsto (fun j => P564.entryTree (P j) (x j).1 (x j).2 m a) atTop (𝓝 (limTree Φ r m z a)) := by
  have hpos : ∀ᶠ j in atTop, 0 < (x j).1.1 := by
    filter_upwards [hn.eventually (lt_mem_nhds hr)] with j h
    refine Nat.pos_of_ne_zero fun e => ?_
    rw [e] at h; simp at h
  -- labels of the address are small for small `ε`
  obtain ⟨δ, hδ, hl⟩ : ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → ∀ i ∈ a, (i : ℝ) < 1 / ε := by
    refine ⟨1 / (a.sum + 1), by positivity, fun ε h1 h2 i hi => ?_⟩
    have h3 : (i : ℝ) ≤ a.sum := by exact_mod_cast List.single_le_sum (fun _ _ => Nat.zero_le _) i hi
    have h4 := one_div_le_one_div_of_le h1 h2
    rw [one_div_one_div] at h4
    linarith
  have near : ∀ ε > 0, ∀ᶠ j in atTop, ∃ J c, joinedDisk (x j).1.2 = some J ∧ capFan J (x j).2 a = some c ∧
      Close Φ z a ε (x j).1.1 (areaUnit (x j).1.1) 1 ⟨J.index, (J.sample, (x j).2), c⟩ := fun ε hε => by
    filter_upwards [H _ (lt_min hε hδ)] with j ⟨h1, F, h2, h3⟩
    obtain ⟨c, h4, h5⟩ := h3 a ha.le (hl _ h1 (min_le_right _ _))
    exact ⟨F.cap, c, h2, h4, close_place hε (P658.callerNear_mono h1 (min_le_left _ _) (fun _ => ha) h5)⟩
  obtain ⟨p0⟩ : Nonempty Pack := by
    obtain ⟨j, J, c, -⟩ := (near 1 one_pos).exists
    exact ⟨⟨J.index, (J.sample, (x j).2), c⟩⟩
  have hp : ∀ j, ∃ p : Pack, ∀ J c, joinedDisk (x j).1.2 = some J → capFan J (x j).2 a = some c → p = ⟨J.index, (J.sample, (x j).2), c⟩ := by
    intro j
    by_cases h : ∃ J c, joinedDisk (x j).1.2 = some J ∧ capFan J (x j).2 a = some c
    · obtain ⟨J, c, h1, h2⟩ := h
      refine ⟨⟨J.index, (J.sample, (x j).2), c⟩, fun J' c' h3 h4 => ?_⟩
      obtain rfl := Option.some.inj (h1.symm.trans h3)
      obtain rfl := Option.some.inj (h2.symm.trans h4)
      rfl
    · exact ⟨p0, fun J c h1 h2 => absurd ⟨J, c, h1, h2⟩ h⟩
  choose p hp using hp
  have H1 := close_scale hP hr hn (p := p) fun ε hε => (near ε hε).mono fun j ⟨J, c, h1, h2, h3⟩ => by
    rw [hp j J c h1 h2]; exact h3
  refine (node_conv h0 hP hr hg m H1).congr' ?_
  filter_upwards [near 1 one_pos, hpos] with j ⟨J, c, h1, h2, _⟩ h3
  rw [hp j J c h1 h2]
  have h4 := congrFun (fresh_tree h1 h3 (x j).2 hm (P j)) a
  refine Eq.trans ?_ h4.symm
  have h5 : callerTree (k := J.index) (J.sample, (x j).2) (freshCaller (k := J.index) (J.sample, (x j).2) J.interior true) (P j)
      (pairAreaUnit (P j)) a = .inr (callerNode (k := J.index) (J.sample, (x j).2) c (Encodable.encode a) (P j) (pairAreaUnit (P j))) := by
    have h2 : descendCaller (k := J.index) (J.sample, (x j).2) (freshCaller (k := J.index) (J.sample, (x j).2) J.interior true) a = some c := h2
    unfold callerTree
    rw [h2]
  unfold patchTree
  rw [h5]

end one
#print axioms tree_conv
end CriticalFK.P1588
