import CriticalFK.P1785Start
import CriticalFK.P1785Limit

/-! P1785: the start rule, the marks and the smallness at the end as closed conditions with an error `ε` and a bound `N`
for the number of the target; what remains when `ε` tends to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open I01 P559 P1291
open P1294 (FirstLabel)

/-- No label strictly inside: the caller stands still. -/
def Still (ε : ℝ) (e : EntryMode) (P : ℝ) (T : S12.PrimaryInput) : Prop :=
  (∀ i, Flat (e.2.2.1 i)) ∧ rootDuration T = 0 ∧ ∀ q, ∀ a : Fin 2, |rootPath T q a - P * vec 1 a| ≤ ε

/-- The target is a label with number at most `N`; all labels before it are flat. -/
def Aimed (ε : ℝ) (N : ℕ) (e : EntryMode) (P : ℝ) (T : S12.PrimaryInput) : Prop :=
  ∃ j ≤ N, (∀ l < j, Flat (e.2.2.1 l)) ∧ ∃ r ∈ Icc (0 : ℝ) 1, e.2.2.1 j = .inr r ∧
    ∀ a : Fin 2, |rootPath T 0 a - P * vec r a| ≤ ε

def Approx (t : Bool) (ε : ℝ) (N : ℕ) (q : EntryMode × ℝ × S12.PrimaryInput) : Prop :=
  Marked t q.1 (q.2.2 []) ∧ (Still ε q.1 q.2.1 q.2.2 ∨
    (Aimed ε N q.1 q.2.1 q.2.2 ∧ Low ε (((N : ℝ≥0) + 1)⁻¹) (rootPath q.2.2, rootDuration q.2.2)))

theorem Still.mono {ε ε' : ℝ} (h : ε ≤ ε') {e P T} (H : Still ε e P T) : Still ε' e P T :=
  ⟨H.1, H.2.1, fun q a => (H.2.2 q a).trans h⟩

theorem Aimed.mono {ε : ℝ} {N N' : ℕ} (h : N ≤ N') {e P T} (H : Aimed ε N e P T) : Aimed ε N' e P T := by
  obtain ⟨j, hj, H⟩ := H
  exact ⟨j, hj.trans h, H⟩

theorem Approx.weaken {t : Bool} {ε ε' : ℝ} (h : ε ≤ ε') {N : ℕ} {q} (H : Approx t ε N q) : Approx t ε' N q := by
  refine ⟨H.1, H.2.imp (fun H => H.mono h) fun H => ⟨?_, fun q hq a => (H.2 q hq a).trans h⟩⟩
  obtain ⟨j, hj, h1, r, h2, h3, h4⟩ := H.1
  exact ⟨j, hj, h1, r, h2, h3, fun a => (h4 a).trans h⟩

theorem Approx.mono {t : Bool} {ε : ℝ} {N N' : ℕ} (h : N ≤ N') {q} (H : Approx t ε N q) : Approx t ε N' q := by
  refine ⟨H.1, H.2.imp_right fun H => ⟨H.1.mono h, H.2.mono ?_⟩⟩
  have : (N : ℝ≥0) ≤ N' := by exact_mod_cast h
  gcongr

theorem closed_all {ι : Sort*} {α : Type*} [TopologicalSpace α] {s : ι → α → Prop} (h : ∀ i, IsClosed {x | s i x}) :
    IsClosed {x | ∀ i, s i x} := by
  have : {x | ∀ i, s i x} = ⋂ i, {x | s i x} := by ext x; simp
  rw [this]; exact isClosed_iInter h

theorem isClosed_flat : IsClosed {l : Unit ⊕ ℝ | Flat l} := by
  have : {l : Unit ⊕ ℝ | Flat l} = {.inl ()} ∪ ({.inr 0} ∪ {.inr 1}) := rfl
  rw [this]
  exact isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)

theorem isClosed_marked (t : Bool) : IsClosed {q : EntryMode × (Unit ⊕ S12.PrimaryNode) | Marked t q.1 q.2} := by
  let g : Unit ⊕ S12.PrimaryNode → Unit ⊕ (ℕ × (Bool × Bool) × ℝ × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) :=
    Sum.map id fun v => (v.1, (v.2.1, v.2.2.1), v.2.2.2.1, v.2.2.2.2.2.2.2)
  let h : EntryMode → Unit ⊕ (ℕ × (Bool × Bool) × ℝ × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)) := fun e =>
    .inr (Encodable.encode ([] : S12.Address), signs t e, 0, e.2.2)
  have hg : Continuous g := continuous_id.sumMap (by fun_prop)
  have hh : Continuous h := by
    have : Continuous (signs t) := by
      cases t
      · show Continuous fun e : EntryMode => e.2.1
        fun_prop
      · exact continuous_const
    exact continuous_inr.comp (by fun_prop)
  have e : {q : EntryMode × (Unit ⊕ S12.PrimaryNode) | Marked t q.1 q.2} = {q | g q.2 = h q.1} := by
    ext ⟨e, x⟩
    constructor
    · rintro ⟨v, rfl, h1, h2, h3, h4⟩
      exact congrArg Sum.inr (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
    · intro hq
      cases x with
      | inl u => cases hq
      | inr v =>
        have hq := Sum.inr.inj hq
        exact ⟨v, rfl, congrArg (·.1) hq, congrArg (·.2.1) hq, congrArg (·.2.2.1) hq, congrArg (·.2.2.2) hq⟩
  rw [e]
  exact isClosed_eq (hg.comp continuous_snd) (hh.comp continuous_fst)

theorem isClosed_constant (ε : ℝ) (a : Fin 2) :
    IsClosed {p : S12.SidePath × ℝ | ∀ q, |p.1 q a - p.2| ≤ ε} := by
  refine isClosed_iff_clusterPt.2 fun p hp => ?_
  have hF : (𝓝 p ⊓ 𝓟 {p : S12.SidePath × ℝ | ∀ q, |p.1 q a - p.2| ≤ ε}).NeBot := hp
  set F := 𝓝 p ⊓ 𝓟 {p : S12.SidePath × ℝ | ∀ q, |p.1 q a - p.2| ≤ ε}
  have hid : Tendsto id F (𝓝 p) := inf_le_left
  have hA : ∀ᶠ x in F, ∀ q, |x.1 q a - x.2| ≤ ε := mem_inf_of_right (mem_principal_self _)
  have h1 : Tendsto (fun x : S12.SidePath × ℝ => x.1) F (𝓝 p.1) := (continuous_fst.tendsto p).comp hid
  have h2 : Tendsto (fun x : S12.SidePath × ℝ => x.2) F (𝓝 p.2) := (continuous_snd.tendsto p).comp hid
  intro q
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨η1, hη1, k1⟩ := near_right h1 q (half_pos hη)
  obtain ⟨m, hm, hm'⟩ := exists_between (show q < q + η1 from lt_add_of_pos_right _ hη1)
  obtain ⟨x, hx, a1, a2⟩ := (hA.and ((k1 m hm hm').and (Metric.tendsto_nhds.1 h2 (η / 2) (half_pos hη)))).exists
  have h4 := hx m
  have h5 := (PiLp.dist_apply_le (x.1 m) (p.1 q) a).trans_lt a1
  rw [Real.dist_eq, abs_lt] at h5 a2
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, a2.1, a2.2]

theorem isClosed_approx (t : Bool) (ε : ℝ) (N : ℕ) : IsClosed {q | Approx t ε N q} := by
  have hm : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => q.1.2.2.1 := by fun_prop
  have hP : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => q.2.1 := by fun_prop
  have hw : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => rootPath q.2.2 :=
    continuous_rootPath.comp (by fun_prop)
  have hd : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => rootDuration q.2.2 :=
    continuous_rootDuration.comp (by fun_prop)
  have flat (l : ℕ) : IsClosed {q : EntryMode × ℝ × S12.PrimaryInput | Flat (q.1.2.2.1 l)} :=
    isClosed_flat.preimage ((continuous_apply l).comp hm)
  refine IsClosed.inter ((isClosed_marked t).preimage (f := fun q : EntryMode × ℝ × S12.PrimaryInput => (q.1, q.2.2 []))
    (by fun_prop)) (IsClosed.union ?_ (IsClosed.inter ?_ ?_))
  · refine IsClosed.inter (closed_all flat) (IsClosed.inter (isClosed_eq hd continuous_const) ?_)
    have h := closed_all (s := fun (a : Fin 2) (q : EntryMode × ℝ × S12.PrimaryInput) =>
      ∀ s, |rootPath q.2.2 s a - q.2.1 * vec 1 a| ≤ ε)
      fun a => (isClosed_constant ε a).preimage (hw.prodMk (hP.mul continuous_const))
    have e : {q : EntryMode × ℝ × S12.PrimaryInput | ∀ s, ∀ a : Fin 2, |rootPath q.2.2 s a - q.2.1 * vec 1 a| ≤ ε} =
        {q | ∀ (a : Fin 2) s, |rootPath q.2.2 s a - q.2.1 * vec 1 a| ≤ ε} := by ext q; exact forall_comm
    rw [← e] at h
    exact h
  · have : {q : EntryMode × ℝ × S12.PrimaryInput | Aimed ε N q.1 q.2.1 q.2.2} = ⋃ j ∈ Finset.range (N + 1),
        ({q | ∀ l < j, Flat (q.1.2.2.1 l)} ∩ ({q | q.1.2.2.1 j ∈ range (Sum.inr : ℝ → Unit ⊕ ℝ)} ∩
          {q | (q.1.2.2.1 j).elim (fun _ => 0) id ∈ Icc (0 : ℝ) 1 ∧
            ∀ a : Fin 2, |rootPath q.2.2 0 a - q.2.1 * vec ((q.1.2.2.1 j).elim (fun _ => 0) id) a| ≤ ε})) := by
      ext q
      simp only [mem_ofPred_eq, Aimed, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, mem_inter_iff]
      refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨r, h1, h2, h3⟩
        rw [h2]; exact ⟨⟨r, rfl⟩, h1, h3⟩
      · rintro ⟨⟨r, hr⟩, h1, h3⟩
        rw [← hr] at h1 h3; exact ⟨r, h1, hr.symm, h3⟩
    change IsClosed {q : EntryMode × ℝ × S12.PrimaryInput | Aimed ε N q.1 q.2.1 q.2.2}
    rw [this]
    refine isClosed_biUnion_finset fun j _ => ?_
    have hj : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => q.1.2.2.1 j := (continuous_apply j).comp hm
    have hr : Continuous fun q : EntryMode × ℝ × S12.PrimaryInput => ((q.1.2.2.1 j).elim (fun _ => 0) id : ℝ) :=
      (continuous_const.sumElim continuous_id).comp hj
    refine IsClosed.inter ?_ (IsClosed.inter (isClosed_range_inr.preimage hj) (IsClosed.inter (isClosed_Icc.preimage hr) ?_))
    · exact closed_all fun l => closed_all (ι := l < j) fun _ => flat l
    · refine closed_all fun a => isClosed_le ?_ continuous_const
      have h1 := (continuous_start a).comp hw
      have h2 : Continuous fun r : ℝ => vec r a := by
        fin_cases a
        · exact continuous_id
        · exact continuous_const.sub continuous_id
      exact (h1.sub (hP.mul (h2.comp hr))).abs
  · exact (isClosed_low ε _).preimage (hw.prodMk hd)

/-! ### Error zero -/

variable {t : Bool} {i : ℕ} {u : BlockPayload} {e : EntryMode} {T : S12.PrimaryInput}

/-- **What remains of the closed conditions.** -/
theorem old_of_approx (H : ∀ ε : ℝ, 0 < ε → ∃ N, Approx t ε N (e, per u i, T))
    (up : ∀ q : ℝ≥0, (q : ℝ≥0∞) < rootDuration T → ∃ δ > 0, Held (rootPath T) q δ)
    (share : ∀ r : ℝ, 0 < r → r < 1 → per u i ≠ 0 → rootPath T 0 = per u i • vec r → ∀ q : ℝ≥0, (q : ℝ≥0∞) < rootDuration T →
      P1294.NearWindow u i r fun Q => ∀ s ≤ q, rootPath Q s - rootPath Q 0 = rootPath T s - rootPath T 0) :
    Old t i u e T := by
  set P := per u i with hP
  refine ⟨(H 1 one_pos).choose_spec.1, ?_⟩
  by_cases hS : ∀ ε > 0, Still ε e P T
  · refine .inl ⟨?_, (hS 1 one_pos).2.1, fun q => ?_⟩
    · rintro ⟨j, r, h1, h2, h3, -⟩
      rcases (hS 1 one_pos).1 j with h | h | h <;> rw [h1] at h
      · cases h
      · exact h2.ne' (Sum.inr.inj h)
      · exact h3.ne (Sum.inr.inj h)
    · ext a
      refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
      rw [zero_add]; exact (hS ε hε).2.2 q a
  right
  push Not at hS
  obtain ⟨ε₀, hε₀, hS⟩ := hS
  have aim : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N, Aimed ε N e P T ∧ Low ε (((N : ℝ≥0) + 1)⁻¹) (rootPath T, rootDuration T) := by
    intro ε hε h
    obtain ⟨N, -, h1 | h1⟩ := H ε hε
    · exact absurd (h1.mono h) hS
    · exact ⟨N, h1⟩
  have low : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℝ≥0, rootDuration T ≤ ((q + δ : ℝ≥0) : ℝ≥0∞) →
      ∀ a : Fin 2, |rootPath T q a| ≤ ε := by
    intro ε hε
    obtain ⟨N, -, h1⟩ := aim (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)
    exact ⟨((N : ℝ≥0) + 1)⁻¹, by positivity, fun q hq a => (h1 q hq a).trans (min_le_left _ _)⟩
  -- a start with a small side is the end
  have dead : (∀ ε : ℝ, 0 < ε → ∃ a : Fin 2, |rootPath T 0 a| ≤ ε) → rootDuration T = 0 ∧ ∀ q, rootPath T q = 0 := by
    intro h
    have hd : rootDuration T = 0 := by
      by_contra h0
      obtain ⟨δ, hδ, hh⟩ := up 0 (pos_iff_ne_zero.2 h0)
      obtain ⟨a, ha⟩ := h (δ / 2) (half_pos hδ)
      have := hh 0 le_rfl a
      linarith [le_abs_self (rootPath T 0 a)]
    refine ⟨hd, fun q => ?_⟩
    ext a
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, -, hb⟩ := low ε hε
    rw [zero_add]
    exact hb q (by rw [hd]; exact zero_le) a
  by_cases hE : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, (r = 0 ∨ r = 1) ∧ ∀ a : Fin 2, |rootPath T 0 a - P * vec r a| ≤ ε
  · left
    obtain ⟨h1, h2⟩ := dead fun ε hε => by
      obtain ⟨r, rfl | rfl, h⟩ := hE ε hε
      · exact ⟨0, by simpa using h 0⟩
      · exact ⟨1, by simpa using h 1⟩
    refine ⟨abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_), h1, h2⟩
    rw [zero_add]
    obtain ⟨r, rfl | rfl, h⟩ := hE ε hε
    · simpa [h2 0] using h 1
    · simpa [h2 0] using h 0
  push Not at hE
  obtain ⟨ε₁, hε₁, hE⟩ := hE
  have first : ∀ ε : ℝ, 0 < ε → ε ≤ min ε₀ ε₁ → ∃ j r, FirstLabel e.2.2.1 j r ∧ ∀ a : Fin 2, |rootPath T 0 a - P * vec r a| ≤ ε := by
    intro ε hε h
    obtain ⟨N, ⟨j, -, h1, r, h2, h3, h4⟩, -⟩ := aim ε hε (h.trans (min_le_left _ _))
    have hne : ¬ (r = 0 ∨ r = 1) := fun h5 => by
      obtain ⟨a, ha⟩ := hE r h5
      exact absurd ((h4 a).trans (h.trans (min_le_right _ _))) (not_le.2 ha)
    push Not at hne
    refine ⟨j, r, ⟨h3, lt_of_le_of_ne h2.1 hne.1.symm, lt_of_le_of_ne h2.2 hne.2, fun l hl s hs hin => ?_⟩, h4⟩
    rcases h1 l hl with h | h | h <;> rw [hs] at h
    · cases h
    · exact hin.1.ne' (Sum.inr.inj h)
    · exact hin.2.ne (Sum.inr.inj h)
  have hm : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  obtain ⟨j, r, hF, -⟩ := first _ hm le_rfl
  have start : rootPath T 0 = P • vec r := by
    ext a
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    rw [zero_add]
    obtain ⟨j', r', hF', h⟩ := first (min ε (min ε₀ ε₁)) (lt_min hε hm) (min_le_right _ _)
    obtain rfl := hF.unique hF'
    obtain rfl := Sum.inr.inj (hF.1.symm.trans hF'.1)
    exact (h a).trans (min_le_left _ _)
  by_cases h0 : P = 0
  · exact .inl ⟨h0, dead fun ε hε => ⟨0, by rw [start, h0, zero_smul]; simpa using hε.le⟩⟩
  · exact .inr ⟨h0, j, r, hF, start, up, low, share r hF.2.1 hF.2.2.1 h0 start⟩

end CriticalFK.P1785
