import CriticalFK.P1311Repair
import CriticalFK.P660Moduli
import CriticalFK.P563Reindex

/-! P1311: how the missing clause `SliceBalance` is supplied. One finite estimate, `SliceEstimate` (the form of
`P660.Gap6` for slices), gives it in the assembly of `P660Plan`; `P660.placed` takes the predicate `SlicedUpTo` below
in place of `P660.BalancedUpTo`. The clause contains `I01.RingBalance` and is stable under `padPrimary`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1311
open I01

/-- Number of triangles of the central ring (blue and red bases together) whose base index lies in `[lo, hi)`. -/
def centralCount (x : PalmSample) (lo hi : ℕ) : ℕ :=
  ((List.finRange (centralPanel x).length).filter fun i =>
    lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length

/-- Slices of the central ring (`none`), or of all rings of one caller (`some A`), are balanced up to `ε P`. -/
def Sliced (ε P : ℝ) (x : PalmSample) : Option S12.Address → Prop
  | none => ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue x → |(centralCount x lo hi : ℝ) - 2 * ((hi : ℝ) - lo)| < ε * P
  | some A => ∀ e ∈ requestTrace x A, ∀ side runs, e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
      |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * P

/-- The finite estimate which the construction has to give (a statement, not proved here). -/
def SliceEstimate : Prop :=
  ∀ (o : Option S12.Address) (ε : ℝ), 0 < ε → Tendsto (fun P : ℝ => pairLaw P {x | ¬ Sliced ε P x o}) atTop (𝓝 0)

/-- In place of `P660.BalancedUpTo`. -/
def SlicedUpTo (ε P : ℝ) (x : PalmSample) : Prop :=
  ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ ∀ o : Option S12.Address, (Encodable.encode o : ℝ) < 1 / ε' → Sliced ε' P x o

theorem sliced_mono (ε δ P : ℝ) (x : PalmSample) (h : ε ≤ δ) : SlicedUpTo ε P x → SlicedUpTo δ P x :=
  fun ⟨ε', h1, h2, h3⟩ => ⟨ε', h1, h2.trans h, h3⟩

theorem Sliced.mono {ε δ P : ℝ} {x : PalmSample} (hP : 0 ≤ P) (h : ε ≤ δ) :
    ∀ {o : Option S12.Address}, Sliced ε P x o → Sliced δ P x o
  | none, hs => fun lo hi h1 h2 => (hs lo hi h1 h2).trans_le (mul_le_mul_of_nonneg_right h hP)
  | some _, hs => fun e he side runs hr lo hi h1 h2 =>
      (hs e he side runs hr lo hi h1 h2).trans_le (mul_le_mul_of_nonneg_right h hP)

/-- The whole slice: the estimate contains the one of `P660.Gap6`. -/
theorem Sliced.balanced {ε P : ℝ} {x : PalmSample} {A : S12.Address} (h : Sliced ε P x (some A)) :
    P660.Balanced A ε P x := by
  intro e he side runs hr
  have h1 := h e he side runs hr 0 runs.length (Nat.zero_le _) le_rfl
  rw [abs_sub_comm]
  simpa using h1

/-- So the estimate for slices implies `P660.Gap6` (written out, to avoid the import of the plan). -/
theorem gap6_of_slices (h : SliceEstimate) (A : S12.Address) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun P : ℝ => pairLaw P {x | ¬ P660.Balanced A ε P x}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (some A) ε hε) (fun _ => zero_le)
    fun _ => measure_mono fun _ hx hs => hx (Sliced.balanced hs)

theorem sliced_likely (h : SliceEstimate) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, pairLaw P {x | ¬ SlicedUpTo ε P x} ≤ ENNReal.ofReal ε := by
  have hf : {o : Option S12.Address | (Encodable.encode o : ℝ) < 1 / ε}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    refine Finite.of_finite_image ((finite_Iio N).subset ?_) (Encodable.encode_injective (α := Option S12.Address)).injOn
    rintro _ ⟨A, hA, rfl⟩
    exact_mod_cast (show _ < _ from hA).trans_le hN
  have h1 : Tendsto (fun P : ℝ => ∑ o ∈ hf.toFinset, pairLaw P {x | ¬ Sliced ε P x o}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum hf.toFinset fun o _ => h o ε hε
  filter_upwards [h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))] with P hP
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le hf.toFinset fun o => {x | ¬ Sliced ε P x o}).trans hP)
  intro x hx
  by_contra hn
  refine hx ⟨ε, hε, le_rfl, fun o ho => ?_⟩
  by_contra hb
  exact hn (mem_iUnion₂.2 ⟨o, hf.mem_toFinset.2 ho, hb⟩)

/-- At one sample, for every extraction whose finite data are eventually balanced up to every `ε`. -/
theorem slice_balance_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, SlicedUpTo ε (p.scale j) (p.finite j ω)) : SliceBalance p ω := by
  have key : ∀ (o : Option S12.Address) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, Sliced ε (p.scale j) (p.finite j ω) o := by
    intro o ε hε
    have h0 : 0 < min ε (1 / ((Encodable.encode o : ℝ) + 1)) := lt_min hε (by positivity)
    filter_upwards [h _ h0, hP.eventually_gt_atTop 0] with j ⟨ε', h1, h2, h3⟩ h4
    refine Sliced.mono h4.le (h2.trans (min_le_left _ _)) (h3 o ?_)
    rw [lt_div_iff₀ h1]
    calc _ < ((Encodable.encode o : ℝ) + 1) * ε' := by nlinarith
      _ ≤ ((Encodable.encode o : ℝ) + 1) * (1 / ((Encodable.encode o : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (h2.trans (min_le_right _ _)) (by positivity)
      _ = 1 := by field_simp
  exact fun ε hε => ⟨key none ε hε, fun A => key (some A) ε hε⟩

/-- The clause survives `padPrimary` (needed in `P563.explorationMesh_pad`). -/
theorem slice_pad {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (n : ℕ) (h : SliceBalance p ω) :
    SliceBalance (P563.padPrimary p n) ω :=
  fun ε hε => ⟨(P563.pad_eventually n _).2 (h ε hε).1, fun a => (P563.pad_eventually n _).2 ((h ε hε).2 a)⟩

end CriticalFK.P1311
#print axioms CriticalFK.P1311.sliced_likely
#print axioms CriticalFK.P1311.slice_balance_of
#print axioms CriticalFK.P1311.slice_pad
