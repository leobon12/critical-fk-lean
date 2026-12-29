import CriticalFK.P2254Clear
import CriticalFK.P2261Tops

/-! P2264, part 1, one caller. Just before a requested jump and at a mark both sides are longer than their least length since an earlier cut, by a multiple of the scale (`gap_of`).
After a requested bridge the length of the cut side is not near a least length of this side over an earlier window (`land_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 P799 P965 P1153 P1374 P1160 P872 P1647 P1648 P2254
open P1645 (Here after_eq designated_request)
open P1644 (Set3 set3_ae Cut Win mn mn_limit mn_arg above sw len no_back lim_flat lim_before lim_after num J)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- A cut which is no step after a jump, and not the start. -/
def Plain : MosaicTime → Prop
  | .mark _ _ _ | .beforeJump _ => True
  | _ => False

/-- The two facts about the paths. -/
structure Way (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  gap : ∀ n t u s, Here p ω n → IsCut h n t → IsCut h n u → Plain u → (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j) →
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s u u j - lw p ω h m n s t u j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c)
  land : ∀ n t u s i, Here p ω n → Wn p ω h m n t u → IsCut h n (.beforeJump i) → (∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) →
    (∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j ≠ lw p ω h m n s (.beforeJump i) (.beforeJump i) j) →
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s (.afterJump i) (.afterJump i) j - lw p ω h m n s t u j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c)

/-- A window ending at a mark or before a jump. -/
theorem gap_of (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) {t u : MosaicTime} (s : F14.Side) (hc : Here p ω n) (ht : IsCut h n t) (hu : IsCut h n u) (hp : Plain u)
    (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s u u j - lw p ω h m n s t u j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := by
  have g := S.ready.base
  have hV : P1311.Legal p ω m h := hadm.mono fun j hj => hj.2.1
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  have hfine := S.fine a v hv
  obtain ⟨f, x, C, e⟩ := P1644.cut_all S hv hf hc hV ht
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all S hv hf hc hV hu
  replace hlt : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [hlt, e, e'] with j h1 h2 h3
    rw [stp, stp, h2.1, h3.1] at h1; exact h1
  have W : Win p ω a v f f' x y := ⟨C, C', hlt.mono fun j hj => hj.le⟩
  obtain ⟨μ, -, hμ⟩ := mn_limit g hv hfine W (num s)
  have hxy : x ≤ y := not_lt.1 fun h1 => by
    obtain ⟨j, h2, h3⟩ := (hlt.and (P1514.lt_end g hv C'.fin C.fin h1)).exists; omega
  have fin : ∀ l, Tendsto (fun j => (len p ω a j (f' j) (num s) : ℝ) / p.scale j) atTop (𝓝 l) → (x < y → P143.BackAt (sw v (num s)) y l → False) → x < y →
      ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s u u j - lw p ω h m n s t u j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := fun l hl hno hxy => by
    refine ⟨l - μ, fun h0 => hno hxy ⟨x, hxy, fun r hr => ?_⟩, (hl.sub hμ).congr' ?_⟩
    · have := above g hv hfine W _ hμ hr.1 hr.2
      linarith
    · filter_upwards [hc, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
      simp only [lw, lowAt, low_self, r1.1, r2.1]
      rw [P1644.low_mn r0 r r2.2 s, P1644.sideLen_eq r0 r r2.2 s]
      push_cast; ring
  by_cases h0 : G (path v) y = 0
  · have h1 : x ≠ y := by
      rintro rfl
      obtain ⟨j, hj⟩ := hlt.exists
      exact hj.ne (C.same_flat C' h0 j)
    have h2 := lt_of_le_of_ne hxy h1
    exact fin _ (lim_flat g hv hfine C'.lt h0 le_rfl (C'.fin.tendsto g hv) _) (fun _ hb => C'.no_loc h0 (zero_le.trans_lt h2) (num s) ⟨_, .inl rfl, .inl hb⟩) h2
  obtain ⟨I, q, hq, hI, hfI⟩ := (C'.fin.resolve_left fun h1 => h0 h1.1).2
  have hx := fun h1 : x = y => (h1 ▸ C : Cut p ω a v f y).at_jump g hv h0 hI
  interval_cases q
  · have h1 : x ≠ y := fun h1 => by
      rcases hx h1 with h2 | h2 <;> obtain ⟨j, a, b, c⟩ := (hlt.and (h2.and hfI)).exists <;> omega
    obtain ⟨s', hne, hs'⟩ := P1644.other (num s)
    exact fin _ (lim_before g hv C'.lt h0 hI le_rfl (C'.fin.tendsto g hv) (hfI.mono fun j hj => by omega) _) (fun _ => no_back hfine hne hs' C'.lt h0) (lt_of_le_of_ne hxy h1)
  · obtain ⟨i', h1⟩ := after_only S hV hv hf (cut_valid hV hu) h0 hI (by filter_upwards [e', hfI] with j a b; rw [a.1, b])
    subst h1
    exact hp.elim

/-- **Where a bridge lands.** -/
theorem land_of (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) {t u : MosaicTime} (s : F14.Side) {i : ℕ} (hc : Here p ω n) (W : Wn p ω h m n t u) (hi : IsCut h n (.beforeJump i))
    (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j)
    (hne : ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j ≠ lw p ω h m n s (.beforeJump i) (.beforeJump i) j) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s (.afterJump i) (.afterJump i) j - lw p ω h m n s t u j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := by
  have g := S.ready.base
  have hV : P1311.Legal p ω m h := hadm.mono fun j hj => hj.2.1
  obtain ⟨a, v, hv, hf⟩ := follow g n hc
  have hF := S.fine a v hv
  have hd : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome := (cut_valid hV hi).mono fun j hj => hj.2.2 i (.inl rfl)
  obtain ⟨I, τ, r0, r1, r2, r3⟩ := designated_limit g hv hf hV.positive (i := i) hd
  obtain ⟨f, x, C, e⟩ := P1644.cut_all S hv hf hc hV W.fst
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all S hv hf hc hV W.lst
  obtain ⟨k, τ', K, eK⟩ := P1644.cut_all S hv hf hc hV hi
  obtain ⟨r, hr, ha, hj⟩ := designated_request hd.exists.choose_spec
  obtain ⟨k', τ'', K', eK'⟩ := P1644.cut_all S hv hf hc hV (.after hr ha hj)
  have eI : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = I j ∧ stp p ω h m n (.afterJump i) j = I j + 1 ∧ I j < (mosaicTrace (p.finite j ω) n).length := by
    filter_upwards [r3, eK'] with j h2 h3
    have h4 : stp p ω h m n (.afterJump i) j = I j + 1 := by simp [stp, requestStep, h2]
    exact ⟨by simp [stp, requestStep, h2], h4, by have := h3.1; have := h3.2; rw [stp] at h4; omega⟩
  have hkI : ∀ᶠ j in atTop, k j = I j := by filter_upwards [eI, eK] with j h1 h2; exact h2.1.symm.trans h1.1
  have tI := at_tendsto g hv r2
  obtain rfl : τ' = τ := NNReal.coe_injective (tendsto_nhds_unique (K.fin.tendsto g hv) (tI.congr' (hkI.mono fun j hj => by simp only [hj])))
  have hτ := K.lt
  have W' : Win p ω a v f f' x y := ⟨C, C', by
    filter_upwards [W.le, e, e'] with j h1 h2 h3
    rw [stp, stp, h2.1, h3.1] at h1; exact h1⟩
  have hfI : ∀ᶠ j in atTop, f' j ≤ I j := by
    filter_upwards [hle, eI, e'] with j h1 h2 h3
    rw [h2.1, stp, h3.1] at h1; exact h1
  have hy : y ≤ τ' := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (C'.fin.tendsto g hv) tI (by
    filter_upwards [hfI, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le))
  obtain ⟨μ, -, hμ⟩ := mn_limit g hv hF W' (num s)
  have ta : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / T p j) atTop (𝓝 τ') := (P1644.at_next r1 r2).tendsto g hv
  have la := lim_after g hv hτ r1 r2 le_rfl ta (.of_forall fun j => Nat.lt_succ_self _) (num s)
  obtain ⟨s', hs1, hs2⟩ := P1644.other (num s)
  have hJ : J (sw v (num s)) τ' := fun e0 => by
    obtain ⟨j, h1, h2, h3, h4, ⟨c, h5⟩, h6⟩ := ((P1644.still_of g hv hs1 hs2 hτ r1 r2 e0).and (hne.and (eI.and (hd.and (hc.and hf))))).exists
    refine h2 ?_
    simp only [lw, lowAt, low_self]
    change ((sideLen _ _ (stp p ω h m n (.afterJump i) j) s : ℕ) : ℤ) = (sideLen _ _ (stp p ω h m n (.beforeJump i) j) s : ℕ)
    rw [h3.1, h3.2.1, P1644.sideLen_eq h5 h6 h3.2.2 s, P1644.sideLen_eq h5 h6 h3.2.2.le s, h1]
  refine ⟨sw v (num s) τ' - μ, fun h0 => ?_, (la.sub hμ).congr' ?_⟩
  · -- the window reaches its limit at a time θ
    have hm : sw v (num s) τ' = μ := by linarith
    obtain ⟨i₁, hi₁⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' (num s)
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    have a₁ : ∀ᶠ j in U, f j ≤ i₁ j ∧ i₁ j ≤ f' j ∧ mn p ω a f f' (num s) j = len p ω a j (i₁ j) (num s) := hU (W'.le.mono hi₁)
    obtain ⟨θ, h', p1, p2, p3, p4, p5, -⟩ := P1644.seen g hv hF W' (num s) hU (a₁.mono fun j h => h.1) (a₁.mono fun j h => h.2.1)
    obtain rfl : h' = μ := tendsto_nhds_unique (p5.congr' (a₁.mono fun j h => by simp only [h.2.2])) (hμ.mono_left hU)
    have hV' := p4.val g hv p3
    have hVτ : P143.Val (sw v (num s)) τ' h' := .inl hm
    rcases (p2.trans hy).eq_or_lt with rfl | hlt
    · rcases p4.jump r1 I r2 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact hJ (h2.symm.trans hm.symm)
      · obtain ⟨j, h3, h4, h5⟩ := (h2.and (a₁.and (hU hfI))).exists
        omega
    · rcases P1644.special g hv hF W' hs2 hμ p1 p2 p3 hV' with h2 | h2
      · exact hF θ τ' h' hτ ⟨num s, s', hs1, .inr (.inr (.inr (.inr (.inr ⟨hlt, h2, hVτ⟩))))⟩
      · exact h2 τ' hτ hlt.ne' hVτ
  · filter_upwards [hc, hf, eI, e, e'] with j ⟨c, r0⟩ r h1 h2 h3
    simp only [lw, lowAt]
    have h4 := h1.2.1
    rw [stp] at h4
    rw [low_self, h4, P1644.sideLen_eq r0 r h1.2.2 s, h2.1, h3.1, P1644.low_mn r0 r h3.2 s]
    push_cast; ring

/-- Almost every sample and choice of marks. -/
theorem way_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Way p z.1 h z.2 := by
  filter_upwards [set3_ae hT hF hp hm] with z S ha
  exact ⟨fun n t u s hc ht hu hp hlt => gap_of S ha s hc ht hu hp hlt, fun n t u s i hc W hi hle hne => land_of S ha s hc W hi hle hne⟩

end CriticalFK.P2264
