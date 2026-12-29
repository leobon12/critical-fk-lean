import CriticalFK.P1550Law
import CriticalFK.P1896

/-! P1550: parts of the assembly of `P1550Plan`: what holds for almost every sample (`nice_ae`), names on the components of a window (`agree_component`), the pool of
one patch (`pick_kernel`), the seeds of one patch (`slice_free`, `slice_shows`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1550
open CriticalFK.I01 CriticalFK.P1759
open CriticalFK.P1602 (RootView rootView)
open K13 (Data IsExploration)
open P1868 (Full IsTidy)

/-- What holds for almost every sample of input and tidy exploration. -/
structure Nice (w : Full) : Prop where
  shown : K13.Realizes w.1.1 w.2
  typ : P1896.Typ (K13.frameOf w)
  ends : ∀ n, K13.Met w.2.1 n → P227.GoodList (K13.source w.2.1 n, K13.target w.2.1 n)

/-- Callers with length in a level of C have different names there. -/
def NamesApart (N : Spot → ℕ → Base → ℕ → ℕ) (C : Window) (w : Full) : Prop :=
  ∀ K n m, isPresent w.2.1.1 n → isPresent w.2.1.1 m → n ≠ m → rimLength w.2.1.1 n (level (.patch C) K) ≠ 0 →
    rimLength w.2.1.1 m (level (.patch C) K) ≠ 0 → N (.patch C) K w.2.1.1 n ≠ N (.patch C) K w.2.1.1 m

/-- Finitely many classes of copies of the frame in every level of C, with partners of equal names (`IsNaming.agree`). -/
def NamesAgree (N : Spot → ℕ → Base → ℕ → ℕ) (C : Window) (ω : ℕ → P1759.Frame) : Prop :=
  ∀ K, Classes (fun u u' => AgreeIn (level (.patch C) K) (fun b b' n m => ∀ k ≤ K, N (.patch C) k b n = N (.patch C) k b' m) u.2 u'.2) ω

section Assembly
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel SurfaceInput Data}

theorem nice_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hF : I01.FieldInputMeasurable) (hx : IsSurface .free x)
    (hq : IsExploration q (I01.inputLaw x)) (ht : IsTidy q (I01.inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, Nice w := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i2 := K13.surface_finite hx
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h := P1860.ends_ae hq
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  have h' := ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (by fun_prop) h
  filter_upwards [h', P1868.joint_ae hF hx hq ht,
    ae_of_ae_map K13.frameOf_measurable.aemeasurable (P1896.frames_ae h0 h1 hm hF hx hq ht (R := fun _ => True) (ae_of_all _ fun _ => trivial)).2] with w a b c
  exact ⟨b.1, c.1, a⟩

/-- What a pool shows on U can be stated on a component of U. -/
theorem on_component {μ : Measure P1759.Frame} [IsProbabilityMeasure μ] {U : Window} {P : Type} [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P)
    [IsMarkovKernel κ] (n : ℕ) : ∃ (P' : Type) (_ : MeasurableSpace P') (_ : StandardBorelSpace P') (κ' : Kernel P1759.Frame P') (_ : IsMarkovKernel κ'),
      ∀ R, OnCopies μ (comp U n) κ' R ↔ OnCopies μ U κ R := by
  rcases (U : Set ℂ).eq_empty_or_nonempty with h0 | hne
  · have e : comp U n = U := by
      refine TopologicalSpace.Opens.ext (Subset.antisymm (comp_le U n) ?_)
      rw [h0]; exact empty_subset _
    rw [e]
    exact ⟨P, inferInstance, inferInstance, κ, inferInstance, fun R => Iff.rfl⟩
  · have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
    exact ⟨S15.LocalPair U × P, inferInstance, inferInstance, H24.withData U κ, inferInstance, fun R => H24.onCopies_data μ (comp_le U n) hne⟩

/-- Names on every component, for a pool which shows directions and central loop. -/
theorem agree_component {μ : Measure P1759.Frame} [IsProbabilityMeasure μ] (hS : SignedLocal μ) {N : Spot → ℕ → Base → ℕ → ℕ} (hN : IsNaming μ N) {U : Window} (hU : LeavesRoom U)
    {P : Type} [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P) [IsMarkovKernel κ]
    (hd : OnCopies μ U κ fun ω => ∀ s t, SameDirections U (ω s) (ω t))
    (hr : OnCopies μ U κ (Classes fun u u' => u.1.2.trace ⊆ onSphere U → u.1.2 = u'.1.2)) (n : ℕ) :
    OnCopies μ U κ (NamesAgree N (comp U n)) := by
  obtain ⟨P', m', s', κ', iκ, h⟩ := on_component (μ := μ) (U := U) κ n
  have hsub : onSphere (comp U n) ⊆ onSphere U := image_mono (comp_le U n)
  suffices k : FrameKnown μ (comp U n) κ' by
    intro _
    exact (h (NamesAgree N (comp U n))).1 (hN.agree (.patch (comp U n)) (comp_room hU n) P' κ' k)
  have k1 := hS (comp U n) (comp_room hU n) (comp_connected U n) P' κ' ((h _).2 (by
    intro _
    filter_upwards [hd] with l hl
    filter_upwards [hl] with ω hω s t W W' a1 a2 a3 a4 using hω s t W W' a1 a2 a3 (a4.trans hsub)))
  have k2 := (h _).2 hr
  intro _
  filter_upwards [k1, k2] with l l1 l2
  filter_upwards [l1, l2] with ω w1 w2
  obtain ⟨m, c, hc⟩ := w2
  exact ⟨w1, m, c, fun s t hst hs => hc s t hst (hs.trans hsub)⟩

end Assembly

/-- One member of a family of three pools, as a kernel. -/
theorem pick_kernel {n : ℕ} (ρ : Kernel RootView (Fin n → Seeds)) [IsMarkovKernel ρ] (D : Fin n → Kernel P1759.Frame Seeds) [∀ i, IsMarkovKernel (D i)]
    (E : Kernel Full (Fin n × ℕ → Seeds)) [IsMarkovKernel E] (i : Fin n) :
    ((((((ρ.comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ piKernel D).comap K13.frameOf K13.frameOf_measurable) ×ₖ (E.map gatherAll)).map encodeAll).map
      fun p => p i) =
    (((((ρ.map fun p => p i).comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ D i).comap K13.frameOf K13.frameOf_measurable) ×ₖ
      (E.map fun e k => e (i,k))).map (((MeasurableEquiv.refl (Seeds × Seeds)).prodCongr many).trans encode₃) := by
  have m : Measurable fun p : Fin n → Seeds => p i := measurable_pi_apply i
  have mi : Measurable fun (e : Fin n × ℕ → Seeds) (k : ℕ) => e (i,k) := measurable_pi_iff.2 fun k => measurable_pi_apply (i,k)
  have i1 := Kernel.IsMarkovKernel.map E (gatherAll_measurable (n := n))
  have i2 := Kernel.IsMarkovKernel.map ρ m
  have i3 := Kernel.IsMarkovKernel.map E mi
  have me : Measurable (((MeasurableEquiv.refl (Seeds × Seeds)).prodCongr many).trans encode₃) := MeasurableEquiv.measurable _
  ext1 w
  rw [Kernel.map_apply _ m, Kernel.map_apply _ encodeAll_measurable, Kernel.map_apply _ me, Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ m, Kernel.map_apply _ mi, Kernel.map_apply _ gatherAll_measurable]
  change ((((ρ (K13.frameOf w).1).prod (Measure.pi fun j => D j (K13.frameOf w))).prod ((E w).map gatherAll)).map encodeAll).map (fun p => p i) = _
  rw [← (measurePreserving_eval (fun j => D j (K13.frameOf w)) i).map_eq]
  change _ = ((((ρ (K13.frameOf w).1).map fun p => p i).prod ((Measure.pi fun j => D j (K13.frameOf w)).map fun p => p i)).prod ((E w).map fun e k => e (i,k))).map _
  rw [Measure.map_prod_map _ _ m m, Measure.map_prod_map _ _ (m.prodMap m) mi, Measure.map_map m encodeAll_measurable,
    Measure.map_map me ((m.prodMap m).prodMap mi)]
  conv_lhs => rw [← Measure.map_id (μ := (ρ (K13.frameOf w).1).prod (Measure.pi fun j => D j (K13.frameOf w)))]
  rw [Measure.map_prod_map _ _ measurable_id gatherAll_measurable, Measure.map_map (m.comp encodeAll_measurable) (measurable_id.prodMap gatherAll_measurable)]
  rfl

section Seeds
variable {Λ : Measure Full} [IsProbabilityMeasure Λ] {n : ℕ} {E : Kernel Full (Fin n × ℕ → Seeds)} [IsMarkovKernel E]

theorem slice_measurable (i : Fin n) : Measurable fun (e : Fin n × ℕ → Seeds) (k : ℕ) => e (i,k) := measurable_pi_iff.2 fun k => measurable_pi_apply (i,k)

theorem slice_law (i : Fin n) : (Measure.infinitePi fun _ : Fin n × ℕ => seedsLaw).map (fun e k => e (i,k)) = Measure.infinitePi fun _ : ℕ => seedsLaw := by
  have h4 : (Measure.infinitePi fun _ : Fin n × ℕ => seedsLaw).map (MeasurableEquiv.curry (Fin n) ℕ Seeds) = Measure.infinitePi fun _ : Fin n => Measure.infinitePi fun _ : ℕ => seedsLaw :=
    Measure.infinitePi_map_curry fun (_ : Fin n) (_ : ℕ) => seedsLaw
  have h5 := congrArg (Measure.map fun p : Fin n → ℕ → Seeds => p i) h4
  rw [Measure.infinitePi_map_eval (μ := fun _ : Fin n => Measure.infinitePi fun _ : ℕ => seedsLaw) i, Measure.map_map (measurable_pi_apply i) (MeasurableEquiv.measurable _)] at h5
  exact h5

/-- The seeds of one patch are independent of the frame. -/
theorem slice_free (hE : (Λ ⊗ₘ E).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.infinitePi fun _ => seedsLaw)) (i : Fin n) :
    (Λ ⊗ₘ E.map fun e k => e (i,k)).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.infinitePi fun _ : ℕ => seedsLaw) := by
  have mf := K13.frameOf_measurable
  have mi := slice_measurable (n := n) i
  have h2 := congrArg (Measure.map (Prod.map id fun (e : Fin n × ℕ → Seeds) (k : ℕ) => e (i,k))) hE
  rw [Measure.map_map (measurable_id.prodMap mi) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id mi, Measure.map_id, slice_law] at h2
  rw [Measure.compProd_map mi, Measure.map_map (by fun_prop) (measurable_id.prodMap mi)]
  exact h2

theorem gather_free (hE : (Λ ⊗ₘ E).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.infinitePi fun _ => seedsLaw)) :
    (Λ ⊗ₘ E.map gatherAll).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.pi fun _ : Fin n => seedsLaw) := by
  have mf := K13.frameOf_measurable
  have h2 := congrArg (Measure.map (Prod.map id (gatherAll (n := n)))) hE
  rw [Measure.map_map (measurable_id.prodMap gatherAll_measurable) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id gatherAll_measurable, Measure.map_id,
    gatherAll_law] at h2
  rw [Measure.compProd_map gatherAll_measurable, Measure.map_map (by fun_prop) (measurable_id.prodMap gatherAll_measurable)]
  exact h2

/-- What the seeds show, they show in the pool of one patch. -/
theorem slice_shows {P : Type} [MeasurableSpace P] (κ : Kernel Full P) [IsMarkovKernel κ] {T : ℕ → Full → Seeds → Prop} (i : Fin n)
    (h : ∀ k, ∀ᵐ r ∂Λ ⊗ₘ E, T k r.1 (r.2 (i,k))) : ∀ᵐ r ∂Λ ⊗ₘ (κ ×ₖ E.map fun e k => e (i,k)), ∀ k, T k r.1 (r.2.2 k) := by
  have mi := slice_measurable (n := n) i
  have iE := Kernel.IsMarkovKernel.map E mi
  have e1 : (Λ ⊗ₘ (κ ×ₖ E.map fun e k => e (i,k))).map (Prod.map id Prod.snd) = (Λ ⊗ₘ E).map (Prod.map id fun e k => e (i,k)) := by
    rw [← Measure.compProd_map measurable_snd, ← Measure.compProd_map mi]
    congr 1
    exact (Kernel.snd_eq _).symm.trans (Kernel.snd_prod _ _)
  have e2 : ∀ᵐ r : Full × (ℕ → Seeds) ∂(Λ ⊗ₘ E).map (Prod.map id fun e k => e (i,k)), ∀ k, T k r.1 (r.2 k) :=
    P192.ae_map_push (measurable_id.prodMap mi) (ae_all_iff.2 h)
  rw [← e1] at e2
  exact ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable e2

end Seeds

end CriticalFK.P1550
#print axioms CriticalFK.P1550.nice_ae
#print axioms CriticalFK.P1550.agree_component
#print axioms CriticalFK.P1550.pick_kernel
#print axioms CriticalFK.P1550.slice_shows
