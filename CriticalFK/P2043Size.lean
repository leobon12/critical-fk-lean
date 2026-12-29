import CriticalFK.P2043Same
import CriticalFK.P2042Pair
import CriticalFK.P754Side
import CriticalFK.P2037Paths

/-! P2043, part 9: **`Sized`** from one real field on U: cells which are the same set have the same area, and callers with one region, one source and one touching point have the same source number.
Two charts of one region in U differ by an automorphism of the disk which carries one real field to the other (`P229.region_aut`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open S05 S11
open P1552 P1553
open P598 (nodeAt sourceOf core kid)
open S04 (DiskState DiskAut autMap diskState boundaryCircle lengthTurn initialArc turn)
open P112 (Cht)
open P2042 (Caller Soft Reg)
open P1863 (GoodDisk)

/-! ### Two charts -/

theorem pulled_id {d : DiskState} (h : d = diskState 2 d.1) : pulledDisk 2 d id = d := by
  unfold pulledDisk
  rw [Function.id_comp, P475.strip_read]
  exact h.symm

theorem comp_of {A : Set ℂ} {χ : ℂ → ℂ} (h : Cht A χ) : IsComponentChart A χ := by
  refine ⟨?_,?_⟩
  · rw [P104.ball_eq]; exact h.diff
  · rw [P104.ball_eq]; exact h.bij

section Charts
variable {q₁ q₂ : QuantumChart} {D₁ D₂ U : Window} {L₁ L₂ : PlaneField} {A₁ A₂ : Set ℂ} {χ₁ χ₂ : ℂ → ℂ}
  (h₁ : P223.Fits q₁ D₁) (h₂ : P223.Fits q₂ D₂) (p₁ : q₁.Pulls 2 L₁ (unitField 2 q₁.disk)) (p₂ : q₂.Pulls 2 L₂ (unitField 2 q₂.disk))
  (hL : restrictField U L₁ = restrictField U L₂) (g₁ : GoodDisk q₁.disk) (g₂ : GoodDisk q₂.disk)
include h₁ h₂ p₁ p₂ hL g₁ g₂

/-- **One set, one area.** -/
theorem area_same (c₁ : Cht A₁ χ₁) (c₂ : Cht A₂ χ₂) (s₁ : A₁ ⊆ IGBlueprint.D) (s₂ : A₂ ⊆ IGBlueprint.D) (e : q₁.embed '' A₁ = q₂.embed '' A₂)
    (hU : q₁.embed '' A₁ ⊆ onSphere U) : (q₁.disk.2.1 : Measure ℂ) A₁ = (q₂.disk.2.1 : Measure ℂ) A₂ := by
  obtain ⟨θ,-,hθ⟩ := P229.region_aut h₁ h₂ p₁ p₂ hL c₁ c₂ s₁ s₂ e hU
  have k : ∀ {d : DiskState} {A : Set ℂ} {χ : ℂ → ℂ}, GoodDisk d → Cht A χ → A ⊆ IGBlueprint.D →
      P158.Fine (pulledDisk 2 d χ) ∧ ((pulledDisk 2 d χ).2.1 : Measure ℂ) univ = (d.2.1 : Measure ℂ) A := fun {d A χ} g c s => by
    obtain ⟨f1,f2⟩ := P158.fine_pulled g.fine (comp_of c) s
    refine ⟨f1,?_⟩
    have h0 : ((pulledDisk 2 d χ).2.1 : Measure ℂ) (points dWin)ᶜ = 0 := by rw [f1.2]; exact (P47.criticalChaos_local _).1
    have hm : AEMeasurable χ ((pulledDisk 2 d χ).2.1 : Measure ℂ) := P53.aemeasurable_on_support h0 (by rw [P104.ptsD]; exact c.diff.continuousOn)
    have := congrArg (fun μ : Measure ℂ => μ univ) f2
    simp only [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at this
    exact this
  obtain ⟨f1,m1⟩ := k g₁ c₁ s₁
  obtain ⟨-,m2⟩ := k g₂ c₂ s₂
  have := (P475.fine_move f1 (P475.pulled_form _ _) hθ).2
  rw [← m1, ← m2, this, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]

/-- **One region, one length.** -/
theorem turn_same (e : q₁.embed '' IGBlueprint.D = q₂.embed '' IGBlueprint.D) (hU : q₁.embed '' IGBlueprint.D ⊆ onSphere U) {x y x' y' : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) (ex : q₁.embed x = q₂.embed x') (ey : q₁.embed y = q₂.embed y') :
    lengthTurn (q₁.disk.2.2 : Measure ℂ) x y = lengthTurn (q₂.disk.2.2 : Measure ℂ) x' y' := by
  obtain ⟨θ,hθ,hf⟩ := P229.region_aut h₁ h₂ p₁ p₂ hL P754.cht_id P754.cht_id Subset.rfl Subset.rfl e hU
  rw [pulled_id g₁.read, pulled_id g₂.read] at hf
  have hν := g₁.intr.boundary g₂.intr hf
  have inj := (P229.fits_emb h₁).inj
  have mv : ∀ {u u' : ℂ}, ‖u‖ = 1 → ‖u'‖ = 1 → q₁.embed u = q₂.embed u' → u = autMap θ u' := fun {u u'} hu hu' h => by
    refine inj (mem_closedBall_zero_iff.2 hu.le) (mem_closedBall_zero_iff.2 (le_of_eq (P88.autMap_circle θ hu'))) ?_
    rw [h]; exact (hθ u' hu'.le).symm
  rw [mv hx hx' ex, mv hy hy' ey]
  unfold lengthTurn
  rw [P1863.arc_move hν g₂.rim.1 hx' hy']
  congr 2
  have := congrArg (fun μ : Measure ℂ => μ univ) hν
  simp only [Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ] at this
  exact this
end Charts

/-! ### One exploration -/

/-- What is used of the charts and branches of one exploration. -/
structure Measured (w : Full) (V : Visits) : Prop where
  callers : ∀ n, Visited V n → ∀ j, Caller w.2 n j ∧ Soft (K13.branchOf w.2.1 n j)
  disks : ∀ n, Visited V n → GoodDisk (K13.quantum w.2.1 n).disk

section One
variable {w : Full} {V : Visits}

/-- A fresh visit. -/
theorem fresh_data (h : K13.IsTour w.2 V) : ∀ a, (V a).start = 0 → (V a).fresh = true ∧ (V a).part = Metric.ball 0 1 ∧ (V a).touch ∈ boundaryCircle ∧
    ((V a).positive = true ↔ (K13.caller w.2.1 (V a).caller).kind = 0) := by
  have en : ∀ {X : K13.Visit} {n : ℕ} {p u : Bool} {z : Sph}, X.Enters w.2.1 n p u z → (p = true ↔ (K13.caller w.2.1 n).kind = 0) →
      X.fresh = true ∧ X.part = Metric.ball 0 1 ∧ X.touch ∈ boundaryCircle ∧ (X.positive = true ↔ (K13.caller w.2.1 X.caller).kind = 0) := fun hE hk =>
    ⟨hE.fresh,hE.part,hE.circle,by rw [hE.positive, hE.caller]; exact hk⟩
  refine K13.address_cases _ (fun _ => en h.blue (iff_of_true rfl (h.roots true).2.1)) (fun _ => en h.red (iff_of_true rfl (h.roots false).2.1)) fun a i _ h0 => ?_
  obtain ⟨j,hj,c,-,hW⟩ := h.children a i
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,hn,hE⟩ := hW; exact en hE hn.1.2.1.symm
  · rw [hW] at h0; exact absurd h0 hj.1.1.1.ne'
  · obtain ⟨n,hn,hE⟩ := hW; exact en hE hn.1.2.1.symm

theorem fresh_iff (h : K13.IsTour w.2 V) (a : S12.Address) : (V a).fresh = true ↔ (V a).start = 0 := by
  refine ⟨fun hf => ?_,fun h0 => (fresh_data h a h0).1⟩
  revert hf
  refine K13.address_cases (fun a => (V a).fresh = true → (V a).start = 0) (fun _ => h.blue.start) (fun _ => h.red.start) (fun a i _ hf => ?_) a
  obtain ⟨j,hj,c,-,hW⟩ := h.children a i
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; exact hE.start
  · rw [hW] at hf; cases hf
  · obtain ⟨n,-,hE⟩ := hW; exact hE.start

/-- The part of a visit has a chart, and its image on the sphere has no slit. -/
theorem part_chart (h : K13.IsTour w.2 V) (M : Measured w V) : ∀ a, (∃ χ, Cht (V a).part χ) ∧ (V a).part ⊆ IGBlueprint.D ∧
    Reg ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := by
  have full : ∀ a, (V a).start = 0 → (∃ χ, Cht (V a).part χ) ∧ (V a).part ⊆ IGBlueprint.D ∧ Reg ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := fun a h0 => by
    have hp := (fresh_data h a h0).2.1
    rw [← P104.ball_eq] at hp
    rw [hp]
    exact ⟨⟨id,P754.cht_id⟩,Subset.rfl,P2067.fits_regular (M.callers _ ⟨a,rfl⟩ 0).1.fits⟩
  refine K13.address_cases _ (full _ h.blue.start) (full _ h.red.start) fun a i _ => ?_
  by_cases h0 : (V (K13.kid a i)).start = 0
  · exact full _ h0
  obtain ⟨j,hj,c,hc,hW⟩ := h.children a i
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0
  · obtain ⟨C,s⟩ := M.callers _ ⟨a,rfl⟩ (V a).goal
    obtain ⟨m,hm,-,-⟩ := P1864.component_spec hc
    rw [hW]
    refine ⟨?_,?_,C.reg s hm⟩
    · obtain ⟨x,J,e,G⟩ := C.node
      have hm' := hm
      unfold K13.Visit.branch at hm'
      rw [e] at hm'
      obtain ⟨a1,a2,-⟩ := P2042.off_node G hm'
      rw [← P104.ball_eq]
      show ∃ χ, Cht (c.chart '' IGBlueprint.D) χ
      rw [a2]
      exact ⟨_,a1.chart G.marks G.sound.fin.fair⟩
    · rw [P104.ball_eq]; exact C.inside hm
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0
end One

/-! ### Tied addresses -/

section Two
variable {U W P O : Window} {w w' : Full} {V V' : Visits}

/-- **Sized.** -/
theorem sized_of (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hN : Near W P O w V w' V') (hPW : onSphere P ⊆ onSphere W)
    (hPU : onSphere P ⊆ onSphere U) (M : Measured w V) (M' : Measured w' V') (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1)
    (hS : ∀ a b, core .marks w.1.1 a ⊆ onSphere P → (V a).start = 0 → (V' b).start = 0 → (V a).positive = (V' b).positive →
      (K13.quantum w.2.1 (V a).caller).embed '' IGBlueprint.D = (K13.quantum w'.2.1 (V' b).caller).embed '' IGBlueprint.D →
      track w.2 (V a).caller (V a).goal 0 = track w'.2 (V' b).caller (V' b).goal 0 →
      (K13.quantum w.2.1 (V a).caller).embed (K13.source w.2.1 (V a).caller) = (K13.quantum w'.2.1 (V' b).caller).embed (K13.source w'.2.1 (V' b).caller)) :
    Sized P O w V w' V' := by
  intro a b hT ht p q hp hq
  obtain ⟨H,hr⟩ := hT.read h h' hF hF' hN hPW
  obtain ⟨p₀,hp₀,hs⟩ := node_shows h.tour a
  obtain ⟨q₀,hq₀,hs'⟩ := node_shows h'.tour b
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  obtain rfl := Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨⟨χ,c⟩,s,r⟩ := part_chart h.tour.1 M a
  obtain ⟨⟨χ',c'⟩,s',r'⟩ := part_chart h'.tour.1 M' b
  have k : core .marks w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := (h.tour.2 a).2.1
  have k' : core .marks w'.1.1 b = closure ((K13.quantum w'.2.1 (V' b).caller).embed '' (V' b).part) := (h'.tour.2 b).2.1
  have e : (K13.quantum w.2.1 (V a).caller).embed '' (V a).part = (K13.quantum w'.2.1 (V' b).caller).embed '' (V' b).part :=
    r.eq r' (k.symm.trans ((hr.core h h' hF hF').trans k'))
  have hU : (K13.quantum w.2.1 (V a).caller).embed '' (V a).part ⊆ onSphere U := subset_closure.trans (k ▸ hT.inside.trans hPU)
  have C := (M.callers _ ⟨a,rfl⟩ (V a).goal).1
  have C' := (M'.callers _ ⟨b,rfl⟩ (V' b).goal).1
  have g := M.disks _ ⟨a,rfl⟩
  have g' := M'.disks _ ⟨b,rfl⟩
  refine ⟨?_,?_⟩
  · have e1 : sourceOf p₀ = (V a).sourceNumber w.2.1 := hs.source
    have e2 : sourceOf q₀ = (V' b).sourceNumber w'.2.1 := hs'.source
    rw [e1, e2]
    unfold K13.Visit.sourceNumber
    by_cases h0 : (V a).start = 0
    · have h0' := hr.zero.1 h0
      obtain ⟨f1,f2,f3,-⟩ := fresh_data h.tour.1 a h0
      obtain ⟨f1',f2',f3',-⟩ := fresh_data h'.tour.1 b h0'
      rw [ite_eq_left f1, ite_eq_left f1']
      rw [f2, f2', ← P104.ball_eq] at e
      rw [f2, ← P104.ball_eq] at hU
      have t0 := hr.track 0 hr.pos
      rw [add_zero, add_zero, h0, h0'] at t0
      obtain ⟨_,_,_,G⟩ := C.node
      obtain ⟨_,_,_,G'⟩ := C'.node
      exact turn_same C.fits C'.fits C.chart.2.2 C'.chart.2.2 hL g g' e hU f3 G.marks.1 f3' G'.marks.1 (ht h0) (hS a b hT.inside h0 h0' hr.positive e t0.symm)
    · have f1 : ¬(V a).fresh = true := fun x => h0 ((fresh_iff h.tour.1 a).1 x)
      have f1' : ¬(V' b).fresh = true := fun x => h0 (hr.zero.2 ((fresh_iff h'.tour.1 b).1 x))
      rw [ite_eq_right f1, ite_eq_right f1']
  · rw [hs.area, hs'.area]
    exact area_same C.fits C'.fits C.chart.2.2 C'.chart.2.2 hL g g' c c' s s' e hU

end Two
end CriticalFK.P2043
#print axioms CriticalFK.P2043.sized_of
