import CriticalFK.P1758Chances
import CriticalFK.P1758Hidden

/-! P1758: exact chances give the pools: independence from both fields, at the prototype and at separated shells. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.P1602

/-- The number which a pool uses. -/
def key : SeedKey := (0,[],0)

theorem key_preserving : MeasurePreserving (fun v : Seeds => v key) seedsLaw seedLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  exact measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) key

theorem seeds_prob : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw; infer_instance

theorem key_lt : ∀ᵐ v ∂seedsLaw, v key < 1 := by
  refine key_preserving.quasiMeasurePreserving.ae (p := fun u : ℝ => u < 1) ?_
  exact (ae_restrict_mem measurableSet_Ico).mono fun u hu => hu.2

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {g : Shape} {f : Local → ℕ → ST3.Loop}
  {m : Local → ℕ → ℝ} {Z : Fields → ℝ≥0∞}

/-- The index j at a place where the chances are proper. -/
def Has (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) (p : Option GridCode) (u : RootView) (j : ℕ) : Prop :=
  Nice g (m (near p u.1)) ∧ Is f m p u j

/-- The index (c,j) at the shells of s with a label in ℕ. -/
def HasShell (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) (s : Finset GridCode) (u : RootView)
    (k : s × ℕ) : Prop := 0 ≤ (ringAt k.1.1).label ∧ Has g f m (some k.1.1) u k.2

/-- Chance of the index j at the place p. -/
def part (g : Shape) (m : Local → ℕ → ℝ) (Z : Fields → ℝ≥0∞) (p : Option GridCode) (F : Fields) (j : ℕ) : ℝ≥0∞ :=
  if Nice g (m (near p F)) then Z F * mass g (label p) (m (near p F)) j else 0

def protoD (g : Shape) (m : Local → ℕ → ℝ) (F : Fields) (j : ℕ) (v : Seeds) : ℝ≥0∞ :=
  protoDensity g (m (near none F)) j (v key)

def shellD (g : Shape) (m : Local → ℕ → ℝ) (s : Finset GridCode) (F : Fields) (k : s × ℕ) (v : s → Seeds) : ℝ≥0∞ :=
  shellDensity g (label (some k.1.1)) (m (near (some k.1.1) F)) k.2 (v k.1 key)

/-- The pool of the prototype. -/
def protoPool (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) : Kernel RootView Seeds :=
  haveI := seeds_prob
  poolKernel seedsLaw (hiddenDensity Prod.fst (Has g f m none) (protoD g m))

/-- The pools of the shells of s. -/
def shellPool (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) (s : Finset GridCode) : Kernel RootView (s → Seeds) :=
  haveI := seeds_prob
  poolKernel (Measure.pi fun _ : s => seedsLaw) (hiddenDensity Prod.fst (HasShell g f m s) (shellD g m s))

theorem near_lengths (h : IsChances x g f m Z) (p : Option GridCode) (j : ℕ) :
    Measurable fun F : Fields => m (near p F) j := (h.lengths j).comp (near_measurable p)

theorem nice_set (h : IsChances x g f m Z) (p : Option GridCode) : MeasurableSet {F : Fields | Nice g (m (near p F))} :=
  nice_measurable g (near_lengths h p)

theorem has_measurable (h : IsChances x g f m Z) (p : Option GridCode) (j : ℕ) : MeasurableSet {u | Has g f m p u j} :=
  (measurable_fst (nice_set h p)).inter (is_measurable h.loops h.lengths p j)

theorem part_measurable (h : IsChances x g f m Z) (p : Option GridCode) (j : ℕ) : Measurable fun F => part g m Z p F j :=
  Measurable.ite (nice_set h p) (h.total.mul (mass_measurable g (near_lengths h p) _ j)) measurable_const

theorem has_chance (h : IsChances x g f m Z) {p : Option GridCode} (hp : Valid p) (j : ℕ) {A : Set Fields}
    (hA : MeasurableSet A) : viewLaw x (Prod.fst ⁻¹' A ∩ {u | Has g f m p u j}) =
      ∫⁻ F in A, part g m Z p F j ∂(viewLaw x).map Prod.fst := by
  have hN := nice_set h p
  have e : Prod.fst ⁻¹' A ∩ {u : RootView | Has g f m p u j} =
      Prod.fst ⁻¹' (A ∩ {F | Nice g (m (near p F))}) ∩ {u | Is f m p u j} := by
    ext u; simp [Has, and_assoc]
  rw [e, h.chance p hp j _ (hA.inter hN), ← lintegral_indicator hA, ← lintegral_indicator (hA.inter hN)]
  refine lintegral_congr fun F => ?_
  by_cases h1 : F ∈ A <;> by_cases h2 : Nice g (m (near p F)) <;> simp [indicator, part, h1, h2]

/-- Mean one of the density over the index, for a place. -/
theorem part_split {p : Option GridCode} {F : Fields} {D : ℕ → ℝ≥0∞}
    (hD : Nice g (m (near p F)) → ∑' j, chance g (label p) (m (near p F)) j * D j = 1) :
    ∑' j, part g m Z p F j * D j = ∑' j, part g m Z p F j := by
  by_cases h : Nice g (m (near p F))
  · have h0 : ∑' k, mass g (label p) (m (near p F)) k ≠ 0 := by
      obtain ⟨r,hr,-⟩ := h.2; exact total_pos hr
    have e : ∀ j, part g m Z p F j = Z F * (∑' k, mass g (label p) (m (near p F)) k) * chance g (label p) (m (near p F)) j :=
      fun j => by
        rw [part, ite_eq_left h, chance, mul_assoc, ENNReal.mul_div_cancel h0 (total_fin h)]
    simp_rw [e, mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hD h, chance_sum h]
  · simp [part, h]

/-- Good views: the lists are good at all places and contain the central loop. -/
def Good (g : Shape) (f : Local → ℕ → ST3.Loop) (m : Local → ℕ → ℝ) : Set RootView :=
  {u | (∀ p, Valid p → Listed (f (near p u.1)) (m (near p u.1)) ∧
    (u.2.trace ⊆ move p '' onSphere protoWindow → ∃ j, Is f m p u j)) ∧
    ((∃ j, 0 < m (near none u.1) j) → Nice g (m (near none u.1)))}

theorem good_ae (h : IsChances x g f m Z) : ∀ᵐ u ∂viewLaw x, u ∈ Good g f m := by
  have h1 : ∀ᵐ u ∂viewLaw x, ∀ p, Valid p → Listed (f (near p u.1)) (m (near p u.1)) ∧
      (u.2.trace ⊆ move p '' onSphere protoWindow → ∃ j, Is f m p u j) :=
    ae_all_iff.2 fun p => by
      by_cases hp : Valid p
      · filter_upwards [h.listed p hp, h.all p hp] with u h2 h3 _ using ⟨h2,h3⟩
      · exact ae_of_all _ fun _ hh => absurd hh hp
  filter_upwards [h1, h.nice] with u h2 h3 using ⟨h2,h3⟩

theorem is_trace {p : Option GridCode} {u : RootView} {j : ℕ} (h : Is f m p u j) :
    u.2.trace = move p '' (f (near p u.1) j).trace := by rw [h.2, P38.loop_map_trace]

theorem is_unique {p : Option GridCode} {u : RootView} (hl : Listed (f (near p u.1)) (m (near p u.1))) {j k : ℕ}
    (hj : Is f m p u j) (hk : Is f m p u k) : j = k :=
  hl.2 j k hj.1 hk.1 ((move p).injective.image_injective ((is_trace hj).symm.trans (is_trace hk)))

theorem has_unique {u : RootView} (hu : u ∈ Good g f m) (j k : ℕ) (hj : Has g f m none u j) (hk : Has g f m none u k) :
    j = k := is_unique (hu.1 none trivial).1 hj.2 hk.2

theorem move_band (c : GridCode) {z : ST3.Sphere} (h : z ∈ move (some c) '' onSphere protoWindow) :
    ∃ w ∈ shellBand ringGeometry (ringAt c), z = pt w := by
  obtain ⟨-,⟨w,hw,rfl⟩,rfl⟩ := h
  have hr := radius_pos c
  have hw' : 1/2 < ‖w - 10‖ ∧ ‖w - 10‖ < 3 := hw
  refine ⟨((ringAt c).radius : ℂ) * w + shellShift c, ?_, rfl⟩
  have e : dist (((ringAt c).radius : ℂ) * w + shellShift c) (ringAt c).center = (ringAt c).radius * ‖w - 10‖ := by
    rw [dist_eq_norm, show ((ringAt c).radius : ℂ) * w + shellShift c - (ringAt c).center = ((ringAt c).radius : ℂ) * (w - 10) by
      unfold shellShift; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  change 1/2 * (ringAt c).radius < dist _ _ ∧ dist _ _ < 3 * (ringAt c).radius
  rw [e]
  constructor <;> nlinarith [hw'.1, hw'.2]

theorem shell_unique {s : Finset GridCode} (hs : Separated s) (hf : ∀ c ∈ s, Free c) {u : RootView}
    (hu : u ∈ Good g f m) (k l : s × ℕ) (hk : HasShell g f m s u k) (hl : HasShell g f m s u l) : k = l := by
  obtain ⟨⟨c,hc⟩,j⟩ := k
  obtain ⟨⟨d,hd⟩,j'⟩ := l
  have vc : Valid (some c) := ⟨hf c hc,hk.1⟩
  have vd : Valid (some d) := ⟨hf d hd,hl.1⟩
  have tc : u.2.trace ⊆ move (some c) '' onSphere protoWindow := by
    rw [is_trace hk.2.2]; exact image_mono ((hu.1 _ vc).1.1 j hk.2.2.1)
  have td : u.2.trace ⊆ move (some d) '' onSphere protoWindow := by
    rw [is_trace hl.2.2]; exact image_mono ((hu.1 _ vd).1.1 j' hl.2.2.1)
  have e : c = d := by
    by_contra hne
    obtain ⟨z,hz⟩ : u.2.trace.Nonempty := range_nonempty _
    obtain ⟨w,hw,e1⟩ := move_band c (tc hz)
    obtain ⟨w',hw',e2⟩ := move_band d (td hz)
    have e3 : w = w' := OnePoint.coe_injective (e1.symm.trans e2)
    exact Set.disjoint_left.1 (hs c hc d hd hne) hw (e3 ▸ hw')
  subst e
  have e4 : j = j' := is_unique (hu.1 _ vc).1 hk.2.2 hl.2.2
  rw [e4]

/-! ### Independence -/

theorem protoD_measurable (h : IsChances x g f m Z) (j : ℕ) : Measurable fun p : Fields × Seeds => protoD g m p.1 j p.2 :=
  protoDensity_measurable g (m := fun p : Fields × Seeds => m (near none p.1))
    (fun j => (near_lengths h none j).comp measurable_fst) j ((measurable_pi_apply key).comp measurable_snd)

theorem protoD_one (u : RootView) (j : ℕ) (h : Has g f m none u j) : ∫⁻ v, protoD g m u.1 j v ∂seedsLaw = 1 := by
  rw [← proto_one h.1 h.2.1]
  exact key_preserving.lintegral_comp (f := protoDensity g (m (near none u.1)) j)
    (protoDensity_measurable g (m := fun _ : ℝ => m (near none u.1)) (fun _ => measurable_const) j measurable_id)

theorem proto_markov (h : IsChances x g f m Z) : IsMarkovKernel (protoPool g f m) := by
  have := seeds_prob
  exact pool_markov _ (hidden_measurable measurable_fst (has_measurable h none) (protoD_measurable h))
    (hidden_int _ protoD_one)

theorem proto_free (h : IsChances x g f m Z) [IsProbabilityMeasure (viewLaw x)] :
    ((viewLaw x) ⊗ₘ protoPool g f m).map (fun r => (r.1.1,r.2)) = ((viewLaw x).map Prod.fst).prod seedsLaw := by
  have := seeds_prob
  exact hidden_free (viewLaw x) seedsLaw measurable_fst (has_measurable h none) (protoD_measurable h) protoD_one
    ((good_ae h).mono fun u hu => has_unique hu) (part_measurable h none) (fun j A hA => has_chance h (p := none) trivial j hA)
    (key_lt.mono fun v hv F => part_split fun hn => proto_split hn hv)

theorem shellD_measurable (h : IsChances x g f m Z) (s : Finset GridCode) (k : s × ℕ) :
    Measurable fun p : Fields × (s → Seeds) => shellD g m s p.1 k p.2 :=
  shellDensity_measurable g (m := fun p : Fields × (s → Seeds) => m (near (some k.1.1) p.1))
    (fun j => (near_lengths h _ j).comp measurable_fst) _ k.2
    ((measurable_pi_apply key).comp ((measurable_pi_apply k.1).comp measurable_snd))

theorem coordinate_preserving (s : Finset GridCode) (c : s) :
    MeasurePreserving (fun v : s → Seeds => v c) (Measure.pi fun _ => seedsLaw) seedsLaw := by
  have := seeds_prob
  exact measurePreserving_eval (fun _ : s => seedsLaw) c

theorem shell_density_measurable (g : Shape) (i j : ℕ) (n : ℕ → ℝ) : Measurable (shellDensity g i n j) :=
  shellDensity_measurable g (m := fun _ : ℝ => n) (fun _ => measurable_const) i j measurable_id

theorem shellD_one (s : Finset GridCode) (u : RootView) (k : s × ℕ) (h : HasShell g f m s u k) :
    ∫⁻ v, shellD g m s u.1 k v ∂(Measure.pi fun _ => seedsLaw) = 1 := by
  rw [← shell_one (i := label (some k.1.1)) h.2.1 h.2.2.1]
  exact (key_preserving.comp (coordinate_preserving s k.1)).lintegral_comp (shell_density_measurable g _ _ _)

theorem shell_markov (h : IsChances x g f m Z) (s : Finset GridCode) : IsMarkovKernel (shellPool g f m s) := by
  have := seeds_prob
  exact pool_markov _ (hidden_measurable measurable_fst
    (fun k => (MeasurableSet.const _).inter (has_measurable h _ _)) (shellD_measurable h s)) (hidden_int _ (shellD_one s))

theorem shell_free (h : IsChances x g f m Z) [IsProbabilityMeasure (viewLaw x)] {s : Finset GridCode} (hs : Separated s)
    (hf : ∀ c ∈ s, Free c) : ((viewLaw x) ⊗ₘ shellPool g f m s).map (fun r => (r.1.1,r.2)) =
      ((viewLaw x).map Prod.fst).prod (Measure.pi fun _ => seedsLaw) := by
  have := seeds_prob
  refine hidden_free (viewLaw x) (Measure.pi fun _ : s => seedsLaw) measurable_fst
    (fun k => (MeasurableSet.const _).inter (has_measurable h _ _)) (shellD_measurable h s) (shellD_one s)
    ((good_ae h).mono fun u hu => shell_unique hs hf hu)
    (w := fun F k => if 0 ≤ (ringAt k.1.1).label then part g m Z (some k.1.1) F k.2 else 0)
    (fun k => by split_ifs; exacts [part_measurable h _ _, measurable_const]) (fun k A hA => ?_) ?_
  · by_cases hl : 0 ≤ (ringAt k.1.1).label
    · simp only [hl, ite_true, HasShell, true_and]
      exact has_chance h (p := some k.1.1) ⟨hf _ k.1.2,hl⟩ k.2 hA
    · simp [hl, HasShell]
  · have h1 : ∀ᵐ v ∂(Measure.pi fun _ : s => seedsLaw), ∀ c : s, v c key < 1 := ae_all_iff.2 fun c =>
      (coordinate_preserving s c).quasiMeasurePreserving.ae key_lt
    filter_upwards [h1] with v hv F
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun c => ?_
    by_cases hl : 0 ≤ (ringAt c.1).label
    · simp only [hl, ite_true]
      exact part_split (p := some c.1) (D := fun j => shellDensity g (label (some c.1)) (m (near (some c.1) F)) j (v c key))
        fun hn => shell_split hn (hv c)
    · simp [hl]

end CriticalFK.P1758
