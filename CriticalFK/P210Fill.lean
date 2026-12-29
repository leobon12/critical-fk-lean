import CriticalFK.P210Cells
import CriticalFK.P210Clauses
import CriticalFK.P201Cells
import CriticalFK.P207Thresholds
import IGBlueprint.Lib.N46_2FinMeaA

/-! P210 (Lemma 6.5): the closed union of a fan is the set off the cells; the cells are Jordan
domains which touch the boundary, but not at the source; each crosscut faces both signs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

section root
variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y : Sph} {z : Cvs} {f : SphereMap}

namespace Rt
variable (h : Rt Ω K V g x y z f)
include h

theorem cls_half : pt '' cls z ⊆ half := image_mono (cls_sub h.nice.thin.1)

theorem K_sub : K ⊆ Ω := by rw [← h.cells, ← h.im]; exact image_mono h.cls_half

theorem K_open : IsOpen K := by
  rw [← h.cells]; exact h.img_open (OnePoint.isOpenMap_coe _ (isOpen_cls h.nice.thin.1)) h.cls_half

/-- The crosscut on the curve of a node, in the domain. -/
theorem node_arc {n : ℕ} {i : Idx n} (hi : ok z n i) (hl : (ty n i).live) {a b : ℝ} (e : Exc half (ncv z n i) a b) :
    Continuous (f ∘ ncv z n i) ∧ InjOn (f ∘ ncv z n i) (Icc 0 1) ∧ (∀ t, (f ∘ ncv z n i) t ∈ closure Ω) ∧ Exc Ω (f ∘ ncv z n i) a b ∧
      Disjoint ((f ∘ ncv z n i) '' Ioo a b) K := by
  have hcl := ncv_cl h.nice hi hl
  refine ⟨h.cont.comp_continuous (ncv_cont h.nice hi hl) hcl, fun u hu v hv e' => ncv_inj h.nice hi hl hu hv (h.inj (hcl u) (hcl v) e'),
    fun t => h.im_cl ▸ mem_image_of_mem f (hcl t), ⟨e.pos, e.lt, e.le, fun h' => e.left ((h.mem_iff (hcl a)).1 h'), fun h' => e.right ((h.mem_iff (hcl b)).1 h'),
      fun t ht => (h.mem_iff (hcl t)).2 (e.inside t ht)⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hk
  rw [← h.cells] at hk
  obtain ⟨w, hw, e'⟩ := hk
  refine ncv_off h.nice hi hl (e.ioo ht) ?_
  rw [← h.inj (subset_closure (h.cls_half hw)) (hcl t) e']; exact hw

/-- **The cells**: components, Jordan domains, and their closures touch the boundary. -/
theorem cell_facts (hf : StripChart f Ω x y) (hpo : pole ∉ Ω) {e : Sph} (he : e ∈ K) : JordanDisk (connectedComponentIn K e) ∧
    (closure (connectedComponentIn K e) ∩ frontier Ω).Nonempty := by
  rw [← h.cells] at he
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := he
  obtain ⟨n, i, σ, hi, ht, hwi⟩ := mem_cls hw
  have hc := h.nice.cht hi
  have hw' : pt w ∈ cht z n i '' half := by rw [← hc.pt_reg]; exact ⟨w, hwi, rfl⟩
  have hsub : cht z n i '' half ⊆ pt '' cls z := cell_sph h.nice hi ht
  have hsh := hsub.trans h.cls_half
  have hpre : IsPreconnected (f '' (cht z n i '' half)) :=
    (half_pre.image _ (hc.cont.mono subset_closure)).image _ (h.cont.mono (hsh.trans subset_closure))
  have hsK : f '' (cht z n i '' half) ⊆ K := by rw [← h.cells]; exact image_mono hsub
  have hopen : IsOpen (cht z n i '' half) := by rw [← hc.pt_reg]; exact OnePoint.isOpenMap_coe _ hc.isOpen_reg
  have hE : connectedComponentIn K (f (pt w)) = f '' (cht z n i '' half) := by
    refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn (mem_image_of_mem f hw') hsK)
    refine conn_sub isPreconnected_connectedComponentIn (fun v hv => ⟨_, h.img_open hopen hsh, hv.2, inter_subset_left⟩) (fun v hv hvc => ?_)
      ⟨_, mem_connectedComponentIn (h.cells ▸ mem_image_of_mem f ⟨w, hw, rfl⟩), mem_image_of_mem f hw'⟩
    have hvK := connectedComponentIn_subset _ _ hv
    rw [h.img_cl (hsh.trans subset_closure)] at hvc
    rw [← h.cells] at hvK
    obtain ⟨u, hu, rfl⟩ := hvc
    obtain ⟨u', hu', e⟩ := hvK
    have h1 : u' = u := h.inj (subset_closure (h.cls_half hu')) ((closure_mono hsh) hu) e
    exact mem_image_of_mem f (cell_closed h.nice hi ht ⟨hu, h1 ▸ hu'⟩)
  rw [hE]
  have hHp : IsRegion half := hf.1.1.1.1
  have hp : ∀ v : ℂ, pt v ∈ half → ∃ u, cht z n i (pt v) = pt u := fun v hv => ⟨_, ((hc.at_pt (pt_half.1 hv)).1).symm⟩
  have hstrip : StripChart (cht z n i) (cht z n i '' half) (cht z n i (pt 0)) (cht z n i pole) :=
    ⟨⟨⟨⟨hHp, ⟨hopen, hHp.2.image _ (hc.cont.mono subset_closure)⟩, (hc.inj.mono subset_closure).bijOn_image, hc.cont.mono subset_closure,
      fun v hv _ => (hc.hol v (pt_half.1 hv)).differentiableAt (hWin.isOpen.mem_nhds (pt_half.1 hv))⟩, hc.cont⟩, rfl, rfl⟩, hc.inj⟩
  have hcl2 : closure (cht z n i '' half) ⊆ closure half := closure_mono hsh
  have h2 := N47_2Fin.strip_after hstrip (Φ := f) (fun hp' => by obtain ⟨v, _, e⟩ := hsh hp'; exact OnePoint.coe_ne_infty v e)
    (h.cont.mono hcl2) (h.inj.mono hcl2) (fun v hv => by
      have hv' := hsh hv
      have h3 : f (pt v) ≠ pole := by
        intro e
        exact hpo (e ▸ h.K_sub (hsK (mem_image_of_mem f hv)))
      exact ⟨h3, hf.1.1.1.2.2.2.2 v hv' h3⟩)
  refine ⟨⟨_, N46_2Fin.disc_ext h2.1.1, fun p hp q hq e => ?_⟩, ?_⟩
  · have h : ∀ {p : Sph}, p ∈ closure disc → HydroBdry.T.symm p ∈ closure half := fun {p} hp => by
      rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      rw [HydroBdry.T.symm_apply_apply]; exact hw
    exact HydroBdry.T.symm.injective (h2.2 (h hp) (h hq) e)
  · obtain ⟨h3, h4⟩ := cell_rim h.nice hi ht
    refine ⟨f (cht z n i (pt 0)), ?_, ?_⟩
    · rw [h.img_cl (hsh.trans subset_closure)]; exact mem_image_of_mem f h3
    · rw [h.opn.frontier_eq, ← h.im_cl]
      exact ⟨mem_image_of_mem f (hcl2 h3), fun h5 => h4 ((h.mem_iff (hcl2 h3)).1 h5)⟩

/-- No cell comes near the source. -/
theorem cell_x {e : Sph} (he : e ∈ K) : x ∉ closure (connectedComponentIn K e) :=
  h.br.off_x isPreconnected_connectedComponentIn ⟨e, mem_connectedComponentIn he⟩ ((connectedComponentIn_subset _ _).trans (h.K_sub.trans subset_closure))
    fun t ht => h.br.off t (connectedComponentIn_subset _ _ ht)

end Rt
end root

variable {U : Window} {K : Set Sph} {V g : Sph → ℝ} {x : Sph} {y : ℕ → Sph} {p : ℕ → Curve} {y₀ : Sph} {z : Cvs} {f : SphereMap}

/-- **The closed union of the fan.** -/
theorem fan_fill (hP : ∀ i, Br (onSphere U) K V g x (y i) (p i).run) (hd : Dens g y) (h : Rt (onSphere U) K V g x y₀ z f) :
    S10.fanTrace U p = closure (onSphere U) \ K := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_closure.sdiff h.K_open)) ?_
  · refine union_subset (fun w hw => ?_) (iUnion₂_subset fun a ha => ?_)
    · rw [h.opn.frontier_eq] at hw; exact ⟨hw.1, fun hk => hw.2 (h.K_sub hk)⟩
    · obtain ⟨i, s, t, h1, rfl⟩ := mem_fan hP ha
      rw [part_trace (hP i).inj h1.pos h1.lt h1.le]
      rintro _ ⟨r, -, rfl⟩
      exact ⟨(hP i).mem r, (hP i).off r⟩
  · rintro w ⟨hw, hwK⟩
    by_cases hwΩ : w ∈ onSphere U
    · refine mem_closure_iff.2 fun N hN hwN => ?_
      rw [← h.im] at hwΩ
      obtain ⟨v, hv, rfl⟩ := hwΩ
      have hO : IsOpen (half ∩ f ⁻¹' N) := (h.cont.mono subset_closure).isOpen_inter_preimage half_open hN
      obtain ⟨n, i, hi, hl, a, b, he, t, ht, htN⟩ := dense_arcs h.nice hv (fun hc => hwK (h.cells ▸ mem_image_of_mem f hc)) hO ⟨hv, hwN⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.node_arc hi hl he
      obtain ⟨j, v', w', h6, h7, -⟩ := on_some hP hd h1 h2 h3 h4 h5
      refine ⟨(f ∘ ncv z n i) t, htN.2, Or.inr (mem_iUnion₂.2 ⟨_, fan_mem hP h6, ?_⟩)⟩
      rw [part_trace (hP j).inj h6.pos h6.lt h6.le]
      exact image_mono Ioo_subset_Icc_self (h7 ▸ mem_image_of_mem _ ht)
    · exact subset_closure (Or.inl (by rw [h.opn.frontier_eq]; exact ⟨hw, hwΩ⟩))

theorem image_comp {W : Set ℂ} {w : ℂ} (hw : w ∈ W) : pt '' connectedComponentIn W w = connectedComponentIn (pt '' W) (pt w) := by
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hw)) (image_mono (connectedComponentIn_subset _ _))) ?_
  have h1 : pt '' (pt ⁻¹' connectedComponentIn (pt '' W) (pt w)) = connectedComponentIn (pt '' W) (pt w) := by
    rw [image_preimage_eq_inter_range]
    exact inter_eq_left.2 ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
  have h2 : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' W) (pt w)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (by show IsPreconnected (pt '' _); rw [h1]; exact isPreconnected_connectedComponentIn)
  rw [← h1]
  refine image_mono (h2.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hw)) fun v hv => ?_)
  obtain ⟨u, hu, e⟩ := connectedComponentIn_subset _ _ hv
  exact OnePoint.coe_injective e ▸ hu

section layer
variable {A : S10.Layer} (hK : K = pt '' (P201.off U A : Set ℂ))
include hK

theorem comp_eq {n : ℕ} (hn : S10.CellIndex U A n) : onSphere (S10.cell U A n) = connectedComponentIn K (pt (S10.rationalPoint n)) := by
  have hw : S10.rationalPoint n ∈ (P201.off U A : Set ℂ) := hn.1
  rw [P201.cell_eq, P201.cel_idx ((P201.cellIndex_iff U A n).1 hn), hK]
  exact image_comp hw

theorem exists_name {e : Sph} (he : e ∈ K) : ∃ n, S10.CellIndex U A n ∧ onSphere (S10.cell U A n) = connectedComponentIn K e ∧ value e ∈ P201.off U A ∧
    S10.layerMean U A (value e) = A.label n := by
  have he' := he
  rw [hK] at he
  obtain ⟨w, hw, rfl⟩ := he
  obtain ⟨h1, h2⟩ := P201.ix_spec (W := P201.off U A) hw
  have h3 := (P201.cellIndex_iff U A _).2 h1
  refine ⟨_, h3, ?_, hw, by rw [P201.layerMean_eq]; exact ite_eq_left hw⟩
  have h4 : pt w ∈ onSphere (S10.cell U A (P201.ix (P201.off U A) w)) := by
    rw [P201.cell_eq, P201.cel_idx h1]; exact ⟨w, h2, rfl⟩
  rw [comp_eq hK h3] at h4 ⊢
  exact connectedComponentIn_eq h4

end layer

end CriticalFK.P210
