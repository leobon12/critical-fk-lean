import CriticalFK.P2020Code
import CriticalFK.P1989
import CriticalFK.P1981

/-! P2126: along a run of charts, the code settles when the target of every disk which is kept whole and inherits its list is the slot number `v j` of its
birth and `v j / Q j` has a limit off the countable set `P2020.Sums`. (`P2020.place_far`, `place_sharp`, `place_fixed`, `code_fixed` for `⌊θ Q j⌋₊`; the
targets are now those of the charts.) -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2126
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988 P2020
open P1302 (callers readsTarget)
open P1986 (Run)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {a : S12.Address} {v : ℕ → ℕ} {θ : ℝ}

theorem spot_far (H : Run c Q M X s) (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) (hv : Tendsto (fun j => (v j : ℝ) / Q j) atTop (𝓝 θ))
    (hθ : θ ∉ Sums c s) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto (fun j => (((v j : ℤ) - y j : ℤ) : ℝ) / Q j) atTop (𝓝 l) := by
  obtain ⟨l, hl, h⟩ := seen_lim H ha hy
  refine ⟨θ - l, fun h => hθ (by rwa [show θ = l by linarith]), ?_⟩
  exact (hv.sub h).congr fun j => by push_cast; ring

theorem spot_sharp (H : Run c Q M X s) (ha : a ∈ callers c) {y : ℕ → ℤ} (hy : Seen c Q M X a y) (hv : Tendsto (fun j => (v j : ℝ) / Q j) atTop (𝓝 θ))
    (hθ : θ ∉ Sums c s) : Sharp fun j => (v j : ℤ) - y j := by
  obtain ⟨l, hl, h⟩ := spot_far H ha hy hv hθ
  exact top_div H.scale hl h

theorem spot_fixed (H : Run c Q M X s) (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) (hv : Tendsto (fun j => (v j : ℝ) / Q j) atTop (𝓝 θ))
    (hθ : θ ∉ Sums c s) :
    ∃ y, Seen c Q M X a y ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (X j) a = some d →
      ∀ p t : ℕ, Rim (X j) a p t → Elig (X j) a t → d.originalRim[v j]? = some t → (p : ℤ) = v j - y j := by
  obtain ⟨z, r, w, hz, hr, hw, hr0, hs⟩ := shift_ex H.firm _ a rfl ha hf
  obtain ⟨ρ, -, hρ⟩ := seen_lim H ha hr
  have hρ0 : 0 < ρ := by
    have h1 : 0 ≤ ρ := ge_of_tendsto hρ ((hr0.eventually_ge_atTop 0).mono fun j hj => div_nonneg (by exact_mod_cast hj) (by linarith [H.one j]))
    refine lt_of_le_of_ne h1 fun h => ?_
    obtain ⟨d, hd⟩ := (P1986.tame_all H ha hr).fixed (h ▸ hρ)
    obtain ⟨j, h2, h3⟩ := (hd.and (hr0.eventually_gt_atTop d)).exists
    exact h3.ne h2.symm
  have mul : ∀ q : ℤ, Seen c Q M X a fun j => q * r j := by
    intro q
    induction q with
    | zero => exact (Seen.const a 0).congr (.of_forall fun j => by simp)
    | succ q ih => exact (seen_plus ih hr).congr (.of_forall fun j => by dsimp only; ring)
    | pred q ih => exact (ih.sub hr).congr (.of_forall fun j => by dsimp only; ring)
  obtain ⟨q, hq⟩ := P1645.emod_fixed (z := fun j => (v j : ℤ) + z j - w j) H.scale hρ0 hρ fun q => by
    obtain ⟨l, hl, h⟩ := spot_far H ha ((seen_plus (mul q) hw).sub hz) hv hθ
    exact .inr ⟨l, hl, h.congr fun j => by congr 2; ring⟩
  refine ⟨fun j => q * r j - z j, (mul q).sub hz, ?_⟩
  filter_upwards [hs, hq, hr0.eventually_gt_atTop 0] with j hs hq hr0 d hd p t hp hE hv
  obtain ⟨h1, h2⟩ := hs d hd
  obtain ⟨⟨k, h3⟩, h4, h5⟩ := h2 p (v j) t hp hE hv
  have h6 := Int.emod_nonneg ((v j : ℤ) + z j - w j) hr0.ne'
  have h7 := Int.emod_lt_of_pos ((v j : ℤ) + z j - w j) hr0
  rw [hq] at h6 h7
  have none : ∀ e : ℤ, -r j < r j * e → r j * e < r j → r j * e = 0 := fun e a b => by
    have : e = 0 := by
      have h1 : -1 < e := by nlinarith
      have h2 : e < 1 := by nlinarith
      omega
    rw [this, mul_zero]
  have := none (k - q) (by rw [mul_sub]; linarith [mul_comm (r j) q]) (by rw [mul_sub]; linarith [mul_comm (r j) q])
  rw [mul_sub] at this
  have := mul_comm (r j) q
  linarith

/-- The target of a loose caller is a slot of its birth whose place has a limit off the countable set. -/
def Placed (c : FiniteChartCode) (Q : ℕ → ℝ) (X : ℕ → PalmSample) (s : ChartScales) (a : S12.Address) : Prop :=
  ∃ (v : ℕ → ℕ) (θ : ℝ), Tendsto (fun j => (v j : ℝ) / Q j) atTop (𝓝 θ) ∧ θ ∉ Sums c s ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (X j) a = some d →
    ∃ t, d.target (X j).2.1 = some t ∧ d.originalRim[v j]? = some t

theorem placed_sharp (H : Run c Q M X s) (h : ∀ a, Loose c (X 0) a → Placed c Q X s a) : LooseSharp c Q M X := by
  intro n hn y hy
  obtain ⟨v, θ, h1, h2, h3⟩ := h n hn
  obtain ⟨y1, k1, k2⟩ := spot_fixed H hn.1 hn.2.1 h1 h2
  refine sharp_congr (spot_sharp H hn.1 (seen_plus k1 hy) h1 h2) ?_
  filter_upwards [h3, k2] with j h3 k2
  obtain ⟨d, hd⟩ := caller_ex (H.draft j) hn.1
  obtain ⟨t, g1, g2⟩ := h3 d hd
  have hE : Elig (X j) n t := ⟨d, hd, (P656.target_spec g1).1⟩
  obtain ⟨p, d', hd', hp⟩ := hE.rim
  cases hd.symm.trans hd'
  have h4 := k2 d hd _ t (show Rim (X j) n (d.disk.boundary.idxOf t) t from ⟨d, hd, List.getElem?_idxOf (List.mem_of_getElem? hp)⟩) hE g2
  have h5 : targetAt (X j) n = d.disk.boundary.idxOf t := by simp [targetAt, hd, g1]
  rw [h5, h4]; ring

/-- **The code settles.** -/
theorem code_placed (H : Run c Q M X s) (h : ∀ a, Loose c (X 0) a → Placed c Q X s a) : Fixed fun j => codeAt c (Q j) (M j) (X j) :=
  code_settles P1989.Gap9_of P1981.Gap10_of H.sep H.firm (placed_sharp H h)

end CriticalFK.P2126
#print axioms CriticalFK.P2126.code_placed
