import CriticalFK.P1758Pools

/-! P1758: exact chances give `RootPools`: the finite list, and the pool of a shell seen from the prototype. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.P1602

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {g : Shape} {f : Local → ℕ → ST3.Loop}
  {m : Local → ℕ → ℝ} {Z : Fields → ℝ≥0∞}

theorem proto_apply (h : IsChances x g f m Z) (u : RootView) : haveI := seeds_prob
    protoPool g f m u = seedsLaw.withDensity (hiddenDensity Prod.fst (Has g f m none) (protoD g m) u) := by
  have := seeds_prob
  exact pool_apply _ (hidden_measurable measurable_fst (has_measurable h none) (protoD_measurable h)) u

theorem shell_apply (h : IsChances x g f m Z) (s : Finset GridCode) (u : RootView) : haveI := seeds_prob
    shellPool g f m s u = (Measure.pi fun _ : s => seedsLaw).withDensity
      (hiddenDensity Prod.fst (HasShell g f m s) (shellD g m s) u) := by
  have := seeds_prob
  exact pool_apply _ (hidden_measurable measurable_fst
    (fun k => (MeasurableSet.const _).inter (has_measurable h _ _)) (shellD_measurable h s)) u

theorem protoD_slice (g : Shape) (m : Local → ℕ → ℝ) (F : Fields) (j : ℕ) : Measurable (protoD g m F j) :=
  (protoDensity_measurable g (m := fun _ : ℝ => m (near none F)) (fun _ => measurable_const) j measurable_id).comp
    (measurable_pi_apply (X := fun _ : SeedKey => ℝ) key)

/-! ### The list -/

/-- All candidates which the pool shows have an index below n. -/
def Below (g : Shape) (m : Local → ℕ → ℝ) (p : Local × Seeds) (n : ℕ) : Prop :=
  ∀ j, protoDensity g (m p.1) j (p.2 key) ≠ 0 → j < n

theorem below_total (g : Shape) (m : Local → ℕ → ℝ) (p : Local × Seeds) : ∃ n, Below g m p n ∨ ∀ k, ¬ Below g m p k := by
  by_cases h : ∃ n, Below g m p n
  · exact h.imp fun _ => Or.inl
  · exact ⟨0,Or.inr fun k hk => h ⟨k,hk⟩⟩

/-- Length of the list. -/
def listLength (g : Shape) (m : Local → ℕ → ℝ) (p : Local × Seeds) : ℕ := Nat.find (below_total g m p)

theorem listLength_measurable (hm : ∀ j, Measurable fun l => m l j) : Measurable (listLength g m) := by
  have hb : ∀ n, MeasurableSet {p | Below g m p n} := fun n => by
    have : {p | Below g m p n} = ⋂ j, {p : Local × Seeds | protoDensity g (m p.1) j (p.2 key) ≠ 0 → j < n} := by
      ext; simp [Below]
    rw [this]
    refine .iInter fun j => MeasurableSet.imp ?_ (.const _)
    exact ((protoDensity_measurable g (m := fun p : Local × Seeds => m p.1) (fun j => (hm j).comp measurable_fst) j
      ((measurable_pi_apply key).comp measurable_snd)) (measurableSet_singleton 0)).compl
  refine measurable_find (below_total g m) fun n => (hb n).union ?_
  have : {p | ∀ k, ¬ Below g m p k} = ⋂ k, {p | Below g m p k}ᶜ := by ext; simp
  change MeasurableSet {p | ∀ k, ¬ Below g m p k}
  rw [this]
  exact .iInter fun k => (hb k).compl

theorem below_list {p : Local × Seeds} (hn : Nice g (m p.1)) (hv : p.2 key < 1) : Below g m p (listLength g m p) := by
  obtain ⟨n,h⟩ := proto_list hn hv
  exact (Nat.find_spec (below_total g m p)).resolve_right fun hh => hh n h

theorem proto_shown (h : IsChances x g f m Z) [IsProbabilityMeasure (viewLaw x)] :
    ∀ᵐ r ∂(viewLaw x) ⊗ₘ protoPool g f m, ∀ j, Only (Has g f m none) r.1 j → j < listLength g m (near none r.1.1,r.2) := by
  have := seeds_prob
  have := proto_markov h
  have hl : Measurable fun r : RootView × Seeds => listLength g m (near none r.1.1,r.2) :=
    (listLength_measurable h.lengths).comp (((near_measurable none).comp measurable_fst.fst).prodMk measurable_snd)
  refine ae_all_iff.2 fun j => ?_
  have hS : MeasurableSet {r : RootView × Seeds | Only (Has g f m none) r.1 j → j < listLength g m (near none r.1.1,r.2)} :=
    (measurable_fst (only_measurable (has_measurable h none) j)).imp (measurableSet_lt measurable_const hl)
  refine (Measure.ae_compProd_iff (p := fun r : RootView × Seeds => Only (Has g f m none) r.1 j →
    j < listLength g m (near none r.1.1,r.2)) hS).2 (ae_of_all _ fun u => ?_)
  by_cases ho : Only (Has g f m none) u j
  · rw [proto_apply h, hidden_one ho.1 ho.2]
    refine (ae_withDensity_iff (protoD_slice g m u.1 j)).2 ?_
    filter_upwards [key_lt] with v hv h0 _
    exact below_list (g := g) (m := m) (p := (near none u.1,v)) ho.1.1 hv j h0
  · exact ae_of_all _ fun _ hh => absurd hh ho

theorem proto_listed (h : IsChances x g f m Z) [IsProbabilityMeasure (viewLaw x)] :
    ∀ᵐ r ∂(viewLaw x) ⊗ₘ protoPool g f m, r.1.2.trace ⊆ onSphere protoWindow →
      ∃ j < listLength g m (S16.localFields protoWindow r.1.1,r.2), r.1.2 = f (S16.localFields protoWindow r.1.1) j := by
  have := proto_markov h
  filter_upwards [proto_shown h, P599.ae_fst_compProd _ (protoPool g f m) (good_ae h)] with r h1 h2 h3
  obtain ⟨j,hj⟩ := (h2.1 none trivial).2 (by simpa [move] using h3)
  refine ⟨j,h1 j ⟨⟨h2.2 ⟨j,hj.1⟩,hj⟩,has_unique h2⟩, ?_⟩
  have := hj.2
  rwa [move, P38.loop_map_refl] at this

/-! ### The pool of a shell, seen from the prototype -/

theorem shell_moved (h : IsChances x g f m Z) {s : Finset GridCode} (hs : Separated s) (hf : ∀ c ∈ s, Free c) (c : s)
    (i : ℕ) (hi : (ringAt c).label = i) {u u' : RootView} (hu : u ∈ Good g f m) (hu' : u' ∈ Good g f m)
    (ha : RootAlike c i u u') : (shellPool g f m s u).map (fun p => p c) ≪ protoPool g f m u' := by
  have := seeds_prob
  have hl : (ringAt c).label.toNat = i := by rw [hi]; rfl
  have hv : Valid (some c.1) := ⟨hf c c.2,by rw [hi]; positivity⟩
  have hc := coordinate_preserving s c
  have e : near none u'.1 = near (some c.1) u.1 := by
    change S16.localFields _ _ = S16.localFields _ (shellFields c (ringAt c.1).label.toNat u.1)
    rw [hl]; exact ha.1
  have ht : move (some c.1) '' u'.2.trace = u.2.trace := by rw [move_shell]; exact ha.2.2
  rw [shell_apply h, proto_apply h]
  by_cases hk : ∃ j, Has g f m (some c.1) u j
  · obtain ⟨j,hj⟩ := hk
    have hs' : HasShell g f m s u (c,j) := ⟨hv.2,hj⟩
    have t1 : u'.2.trace = (f (near (some c.1) u.1) j).trace :=
      (move (some c.1)).injective.image_injective (ht.trans (is_trace hj.2))
    have hj' : Has g f m none u' j := by
      obtain ⟨k,hk⟩ := (hu'.1 none trivial).2 (by
        rw [t1]; simpa [move] using (hu.1 _ hv).1.1 j hj.2.1)
      have t2 := is_trace hk
      rw [show (move none : ST3.Sphere → ST3.Sphere) = id from rfl, image_id, t1, e] at t2
      have hjk : j = k := (hu.1 _ hv).1.2 j k hj.2.1 (e ▸ hk.1) t2
      exact ⟨e ▸ hj.1,hjk ▸ hk⟩
    rw [hidden_one hs' (fun k l => shell_unique hs hf hu k l), hidden_one hj' (has_unique hu')]
    have md := shell_density_measurable g (label (some c.1)) j (m (near (some c.1) u.1))
    have mk : Measurable fun v : Seeds => v key := measurable_pi_apply key
    have mD := protoD_slice g m u'.1 j
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
    rw [withDensity_apply _ hE, lintegral_eq_zero_iff mD] at h0
    rw [Measure.map_apply hc.measurable hE, withDensity_apply _ (hc.measurable hE)]
    refine (hc.setLIntegral_comp_preimage hE (md.comp mk)).trans ?_
    rw [lintegral_eq_zero_iff (md.comp mk)]
    refine h0.mono fun v hv0 => ?_
    have h1 : protoDensity g (m (near (some c.1) u.1)) j (v key) = 0 := by rw [← e]; exact hv0
    have h2 : pick (chance g (label (some c.1)) (m (near (some c.1) u.1))) (v key) ≠ j := fun h3 => proto_pos hj.1 h3 h1
    simp [shellDensity, h2]
  · have hn : ∀ j, ¬ Has g f m none u' j := fun j hj => hk <| by
      have t1 := is_trace hj.2
      rw [show (move none : ST3.Sphere → ST3.Sphere) = id from rfl, image_id] at t1
      obtain ⟨k,hk⟩ := (hu.1 _ hv).2 (by
        rw [← ht, t1]; exact image_mono ((hu'.1 none trivial).1.1 j hj.2.1))
      exact ⟨k,e ▸ hj.1,hk⟩
    rw [hidden_none hn, show (fun _ : Seeds => (1:ℝ≥0∞)) = 1 from rfl, withDensity_one]
    refine ((withDensity_absolutelyContinuous _ _).map hc.measurable).trans ?_
    rw [hc.map_eq]

/-- **Exact chances give the pools for the central loop.** -/
theorem rootPools_of (hF : FieldInputMeasurable) (hC : Chances) : RootPools := by
  intro Ω _ x hx hP
  obtain ⟨g,f,m,Z,h⟩ := hC Ω x hx hP
  have := viewLaw_prob hF hx
  refine ⟨protoPool g f m,shellPool g f m,proto_markov h, ?_, ⟨listLength g m,fun p => f p.1,
    listLength_measurable h.lengths,fun j => (h.loops j).comp measurable_fst,proto_listed h⟩, fun s hs hf => ⟨shell_markov h s, ?_⟩,
    Good g f m,good_ae h,fun s hs hf c i hi u hu u' hu' ha => shell_moved h hs hf c i hi hu hu' ha⟩
  · rw [← viewLaw_fst]; exact proto_free h
  · rw [← viewLaw_fst]; exact shell_free h hs hf

end CriticalFK.P1758
#print axioms CriticalFK.P1758.rootPools_of
