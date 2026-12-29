import CriticalFK.P587Tests
import CriticalFK.P587Code

/-! The rows and the selected tests of the exact choice of a retained sample (pp.199--202). -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ} {f : AddressFrame d}

/-- What the retained event says about the tags. -/
def Witnessed (f : AddressFrame d) (o : WitnessObservation d) (C c' α : ℝ)
    (w : TagTable d f.scales.J) (q : Fin (f.scales.J+1) → Fin d → ℤ) : Prop :=
  ∀ i : Fin (f.scales.J+1), i.val ∈ f.probes → i.val ∉ f.failed w → ∀ a,
    WitnessHolds o f.scales f.L C c' α a i (assignedNat f.stride f.omission i) (w i a) (q i a)

theorem Regime.L_ge (h : Regime f) : 1 ≤ f.L := by
  have h1 := h.log_ratio
  have h2 : (1 : ℝ) ≤ f.stride := by exact_mod_cast h.stride
  unfold AddressFrame.L; nlinarith

theorem Regime.exp_ge (h : Regime f) : 2 ≤ Real.exp (2*f.L) := by
  have h1 := h.L_ge
  have := Real.add_one_le_exp (2*f.L); linarith

theorem link_tag (w : TagTable d f.scales.J) (e : Fin w.links) :
    w (w.link e).1 (w.link e).2 = .nearLink (w.ends e).1 (w.ends e).2 := by
  have h : (w.link e) ∈ w.linkSet := (w.linkSet.equivFin.symm e).2
  obtain ⟨u,v,h⟩ := (Finset.mem_filter.1 h).2
  unfold TagTable.ends
  rw [h]

/-- The probe of a link is a successful probe, and the near link holds. -/
theorem link_near {o : WitnessObservation d} {C c' α : ℝ} {w : TagTable d f.scales.J}
    {q : Fin (f.scales.J+1) → Fin d → ℤ} (hp : f.Proper w) (hw : Witnessed f o C c' α w q)
    (e : Fin w.links) :
    (0 ≤ q (w.link e).1 (w.link e).2 ∧ (q (w.link e).1 (w.link e).2 : ℝ) ≤ f.scales.T) ∧
      NearLink o.main (o.base (w.link e).2) (q (w.link e).1 (w.link e).2) (w.ends e).1 (w.ends e).2
        (Real.exp (2*f.L) * f.scales.r (w.link e).1)
        (Real.exp (Real.sqrt f.L) * f.scales.P (w.link e).1) := by
  have ht := link_tag w e
  have h1 : (w.link e).1.val ∈ f.probes := by
    by_contra h
    rw [hp.1 _ _ h] at ht; simp at ht
  have h2 : (w.link e).1.val ∉ f.failed w := by
    intro h
    obtain ⟨-,h3,a,ha⟩ := Finset.mem_filter.1 h
    have := hp.2.1 _ a ha (w.link e).2
    rw [show (⟨(w.link e).1.val,h3⟩ : Fin (f.scales.J+1)) = (w.link e).1 from rfl] at this
    rw [this] at ht; simp at ht
  have h3 := hw _ h1 h2 (w.link e).2
  rw [ht] at h3
  exact ⟨⟨h3.1,h3.2.1⟩,h3.2.2⟩

theorem erasedRange_nonneg (X : ℤ → Fin 2 → ℤ) (a b : ℤ) (P : ℝ) : 0 ≤ erasedRange X a b P := by
  unfold erasedRange; exact Nat.cast_nonneg _

/-- All rows of the exact choice hold for its representatives. -/
theorem choice_rows (h : Regime f) {o : WitnessObservation d} {C c' α : ℝ}
    {w : TagTable d f.scales.J} {q : Fin (f.scales.J+1) → Fin d → ℤ} (hp : f.Proper w)
    (hw : Witnessed f o C c' α w q) {c : f.Code w} (y : f.Assignment w c)
    (hl : AddressFrame.leavesOf y = repLeaves w o.base q o.main)
    (hbin : ∀ e, (y.bin e).val = erasureBin (erasureSize o.main
          (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
          (f.scales.P (w.link e).1)))
    (hrep : ∀ e, firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
            q (w.link e).1 (w.link e).2 ∧
          q (w.link e).1 (w.link e).2 ≤
            lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e ∧
          (repLeaves w o.base q o.main).time (Fin.natAdd d e) = representative o.main
            (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
            (q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1)) :
    RowsHold o.main (AddressFrame.graphOf y) ∧
    ∀ e, Real.exp (2*f.L) * f.scales.r (w.link e).1 ≤
        2 * |((AddressFrame.leavesOf y).time (Fin.natAdd d e) : ℝ) -
          (AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2)| := by
  have hT := h.T_pos
  have hR := h.R_two
  have key : ∀ e : Fin w.links,
      |((repLeaves w o.base q o.main).time (Fin.natAdd d e) : ℝ) - q (w.link e).1 (w.link e).2| <
        f.scales.r (w.link e).1 := by
    intro e
    have h1 := P404.representative_box (f.trueLeaves w o.base q)
      (Fin.addCases (fun _ => false) fun _ => true) o.main f.scales hT hR f.shift (Fin.natAdd d e)
      (by simp [AddressFrame.trueLeaves]; exact (link_near hp hw e).1.1)
    have h2 := P404.box_close (P404.r_pos hT hR _) h1
    have e1 : (f.trueLeaves w o.base q).depth (Fin.natAdd d e) = (w.link e).1.val := depth_link w e
    have e2 : (f.trueLeaves w o.base q).time (Fin.natAdd d e) = q (w.link e).1 (w.link e).2 := by
      simp [AddressFrame.trueLeaves]
    rw [e1, e2] at h2
    exact h2
  have hE := h.exp_ge
  constructor
  · intro e
    have hn := (link_near hp hw e).2
    obtain ⟨h1,h2,h3⟩ := hrep e
    have hr : 0 < f.scales.r (w.link e).1 := P404.r_pos hT hR _
    have hP : 0 < f.scales.P (w.link e).1 := (h.small _ (w.link e).1.isLt.le).2
    have hside : o.base (w.link e).2 < q (w.link e).1 (w.link e).2 →
        o.base (w.link e).2 ≤ representative o.main
          (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1) := by
      intro hlt
      have h4 := key e
      rw [h3] at h4
      have h5 := hn.1
      have hlt' : (o.base (w.link e).2 : ℝ) < q (w.link e).1 (w.link e).2 := by exact_mod_cast hlt
      rw [abs_of_pos (by linarith)] at h5
      have h6 := (abs_lt.1 h4).1
      have : (o.base (w.link e).2 : ℝ) ≤ representative o.main
          (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (q (w.link e).1 (w.link e).2) (f.scales.P (w.link e).1) := by nlinarith
      exact_mod_cast this
    have hrow := near_row o.main (f.scales.P (w.link e).1) _ _ (w.ends e).1 (w.ends e).2 h1 h2 hP
      (by positivity) hn hside
    simp only at hrow
    rw [← h3, ← hl] at hrow
    have hbase : (AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2) =
        o.base (w.link e).2 := by rw [hl, repLeaves_base]
    rw [← hbase] at hrow
    have hW : 2*(Real.exp (Real.sqrt f.L) * f.scales.P (w.link e).1 + erasedRange o.main
        (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
        (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
        (f.scales.P (w.link e).1)) ≤
        rowTolerance 2 (f.scales.P (w.link e).1) f.L (y.bin e).val := by
      rw [hbin]
      set G := erasureSize o.main (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
        (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
        (f.scales.P (w.link e).1) with hG
      have hG0 : 0 ≤ G := div_nonneg (erasedRange_nonneg _ _ _ _) hP.le
      have h7 := (P413.E11_5_of G 2 (f.scales.P (w.link e).1) f.L hG0 two_pos hP).2.2.2
      refine le_trans (le_of_eq ?_) h7
      have : erasedRange o.main (firstTerminalState c (f.codeLayout w c) f.scales f.shift e)
          (lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e)
          (f.scales.P (w.link e).1) = f.scales.P (w.link e).1 * G := by
        rw [hG]; unfold erasureSize; field_simp
      rw [this]; ring
    change |(endpointHeight o.main ((AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2))
        (w.ends e).1 : ℝ) - endpointHeight o.main ((AddressFrame.leavesOf y).time (Fin.natAdd d e))
          (w.ends e).2| ≤ rowTolerance 2 (f.scales.P (w.link e).1) f.L (y.bin e).val ∧
      ∀ t : ℤ, min ((AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2))
          ((AddressFrame.leavesOf y).time (Fin.natAdd d e)) ≤ t →
        t ≤ max ((AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2))
          ((AddressFrame.leavesOf y).time (Fin.natAdd d e)) →
        (o.main ((AddressFrame.leavesOf y).time (Fin.castAdd w.links (w.link e).2)) (w.ends e).1 : ℝ) -
          rowTolerance 2 (f.scales.P (w.link e).1) f.L (y.bin e).val ≤ o.main t (w.ends e).1 ∧
        (o.main ((AddressFrame.leavesOf y).time (Fin.natAdd d e)) (w.ends e).2 : ℝ) -
          rowTolerance 2 (f.scales.P (w.link e).1) f.L (y.bin e).val ≤ o.main t (w.ends e).2
    refine ⟨hrow.1.trans hW, fun t ht1 ht2 => ?_⟩
    have := hrow.2 t ht1 ht2
    constructor <;> linarith [this.1,this.2]
  · intro e
    rw [hl, repLeaves_base]
    have h4 := key e
    have h5 := (link_near hp hw e).2.1
    have hr : 0 < f.scales.r (w.link e).1 := P404.r_pos hT hR _
    have h6 := abs_sub_le (q (w.link e).1 (w.link e).2 : ℝ)
      ((repLeaves w o.base q o.main).time (Fin.natAdd d e)) (o.base (w.link e).2)
    rw [abs_sub_comm] at h4
    nlinarith

theorem center_some {n : ℕ} (F : Leaves n) (r : ℝ) (R j : ℕ) (v e : Fin n)
    (h : F.center r R j v = some e) : F.node r e = v ∧ F.RegularCenter r R j e := by
  unfold Leaves.center at h
  simp only at h
  split_ifs at h with hS
  have := Finset.min'_mem _ hS
  rw [Option.some.inj h] at this
  exact (Finset.mem_filter.1 this).2

theorem probeAt_some {w : TagTable d f.scales.J} {j : ℕ} {i : Fin (f.scales.J+1)}
    (h : f.probeAt w j = some i) :
    i.val ∈ f.probes ∧ i.val ∉ f.failed w ∧ j ∈ assignedNat f.stride f.omission i.val := by
  unfold AddressFrame.probeAt at h
  simp only at h
  split_ifs at h with hS
  have := Finset.min'_mem _ hS
  rw [Option.some.inj h] at this
  exact (Finset.mem_filter.1 this).2

/-- The base which is charged at a singleton lies in the node of the singleton. -/
theorem singleton_node {n m : ℕ} (D : EqualityData n m) (r : ℝ) (j : ℕ) {u v : Fin n}
    (hv : v ∈ D.singletons r j) (hu : u ∈ D.leaves.nodes r j) (h : D.component r j u = v) :
    u = v := by
  have hS : ((D.leaves.nodes r j).filter (D.Connected r j u)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨hu, Relation.EqvGen.refl u⟩⟩
  have hm := Finset.min'_mem _ hS
  have hc : D.component r j u = ((D.leaves.nodes r j).filter (D.Connected r j u)).min' hS := by
    simp only [EqualityData.component]; rw [dite_eq_left hS]
  rw [← hc, h] at hm
  obtain ⟨hvn,hcon⟩ := Finset.mem_filter.1 hm
  exact P400.singleton_nodes_eq D r j hu hvn hcon (by rw [h]; exact hv)

theorem charged_some {w : TagTable d f.scales.J} (D : EqualityData (d+w.links) w.links) {j : ℕ}
    {v : Fin (d+w.links)} {z : Fin (f.scales.J+1) × Fin d}
    (h : AddressFrame.charged (f := f) D j v = some z) :
    (z.1.val ∈ f.probes ∧ z.1.val ∉ f.failed w ∧ j ∈ assignedNat f.stride f.omission z.1.val) ∧
    Fin.castAdd w.links z.2 ∈ D.bases ∧
    D.component (f.scales.r j) j (D.leaves.node (f.scales.r j) (Fin.castAdd w.links z.2)) = v := by
  unfold AddressFrame.charged at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨i,hi,e,he,a,ha,rfl⟩ := h
  refine ⟨probeAt_some hi, ?_⟩
  have hs := (P405.U11_2_Selection_of _ _ D f.scales j v fun _ => true).2 e he
  have hea : e = Fin.castAdd w.links a := by
    revert ha
    refine Fin.addCases (fun b => ?_) (fun b => ?_) e
    · simp
    · simp
  subst hea
  exact ⟨hs.1,hs.2.2.1⟩

/-- L11.5: every selected test holds. -/
theorem choice_tests (h : Regime f) {o : WitnessObservation d} {C c' α : ℝ} (hC : 0 < C)
    {w : TagTable d f.scales.J} {q : Fin (f.scales.J+1) → Fin d → ℤ}
    (hw : Witnessed f o C c' α w q) (x : Fin f.horizon → S08.RawMove) (shift : Fin 2 → ℝ)
    (hX : ∀ t : ℤ, t ≤ f.horizon → ∀ c, (o.main t c : ℝ) = S22.wordHeight x t c + shift c)
    (D : EqualityData (d+w.links) w.links) (hrows : RowsHold o.main D)
    (hdepth : D.leaves.depth = w.depth)
    (hbase : ∀ a, D.leaves.time (Fin.castAdd w.links a) = o.base a)
    (v : Fin (d+w.links)) (j : ℕ) (hj : j ≤ f.scales.J) (τ : S22.ShellTest (d+w.links))
    (hτ : AddressFrame.testOf (f := f) D v j = some τ) :
    Pass D.leaves f.scales (C+1) c' x τ := by
  have hT := h.T_pos
  have hR := h.R_two
  have hr' := (h.small (j+1) (by omega)).1
  have hP' := (h.small (j+1) (by omega)).2
  have hr := P404.r_pos hT hR j
  have hR64 : (64 : ℝ) ≤ f.scales.R := by exact_mod_cast h.ratio
  have hsucc : f.scales.r j = f.scales.R * f.scales.r (j+1) := by
    unfold Scales.r; rw [pow_succ]; field_simp
  have hrr : 4*f.scales.r (j+1) ≤ f.scales.r j := by rw [hsucc]; nlinarith
  have hnear : f.scales.r j / (f.scales.R : ℝ)^4 ≤ f.scales.r (j+1) := by
    rw [hsucc, div_le_iff₀ (by positivity)]
    have : (f.scales.R : ℝ) ≤ (f.scales.R : ℝ)^4 := by
      calc (f.scales.R : ℝ) = (f.scales.R : ℝ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  unfold AddressFrame.testOf at hτ
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hτ
  obtain ⟨e,he,hτ⟩ := hτ
  obtain ⟨hev,hreg⟩ := center_some _ _ _ _ _ _ he
  split_ifs at hτ with hwin hsing
  · -- a singleton with its charged base
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hτ
    obtain ⟨z,hz,t,ht,rfl⟩ := hτ
    obtain ⟨⟨hz1,hz2,hz3⟩,hzb,hzc⟩ := charged_some D hz
    have hnode := singleton_node D _ _ hsing (Finset.mem_image_of_mem _ (by
      simp only [Leaves.active, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdepth, depth_base]; exact hj)) hzc
    have hd := P405.near_center D.leaves hr (by omega : 1 ≤ f.scales.R) hreg (hnode.trans hev.symm)
    rw [hbase] at hd
    have hd' : |(o.base z.2 : ℝ) - D.leaves.time e| ≤ f.scales.r (j+1) := hd.le.trans hnear
    have hW := hw z.1 hz1 hz2 z.2
    have hbit : ∀ b : Bit, PositiveBit o.main (o.base z.2) b (f.scales.r (j+1)) (2*f.scales.r j)
        (C*f.scales.P (j+1)) → ∃ t : ℤ, |(t : ℝ) - D.leaves.time e| ≤ 4*f.scales.r (j+1) ∧
        ∀ q ∈ S22.testWindow (D.leaves.time e) (f.scales.r j),
          (if (bitPair b).1 = 0 then
              S22.shellAnchor (D.leaves.time e) (f.scales.r (j+1)) (bitPair b).1 ≤ q
            else q ≤ S22.shellAnchor (D.leaves.time e) (f.scales.r (j+1)) (bitPair b).1) →
          (o.main t (bitPair b).2 : ℝ) - (C+1)*f.scales.P (j+1) ≤ o.main q (bitPair b).2 := by
      intro b hb
      refine ⟨o.base z.2, hd'.trans (by linarith), fun q hq ha => ?_⟩
      have := bit_wall o.main hr' hrr hd' hb q hq ha
      nlinarith
    rcases htag : w z.1 z.2 with _ | ⟨b,b'⟩ | ⟨u,u'⟩ | ⟨b,g⟩ | _
    · rw [htag] at ht hW
      obtain rfl := (Option.some.inj ht).symm
      exact pass_singular D.leaves f.scales (C+1) c' o.main x shift hX e j ∅ (by linarith) hrr hwin
        (o.base z.2) hd' (hW j hz3)
    · rw [htag] at ht hW
      obtain rfl := (Option.some.inj ht).symm
      refine pass_bits D.leaves f.scales (C+1) c' o.main x shift hX e j _ hr' hrr hwin ?_
      intro b0 hb0
      rcases Finset.mem_insert.1 hb0 with rfl | hb0
      · exact hbit b (hW.2 j hz3).1
      · obtain rfl := Finset.mem_singleton.1 hb0
        exact hbit b' (hW.2 j hz3).2
    · rw [htag] at ht; simp [tagTest] at ht
    · rw [htag] at ht hW
      obtain rfl := (Option.some.inj ht).symm
      refine pass_bits D.leaves f.scales (C+1) c' o.main x shift hX e j _ hr' hrr hwin ?_
      intro b0 hb0
      obtain rfl := Finset.mem_singleton.1 hb0
      exact hbit b (hW j hz3).1
    · rw [htag] at ht; simp [tagTest] at ht
  · -- a node of a precise row
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hτ
    obtain ⟨a,ha,rfl⟩ := hτ
    obtain ⟨-,hwid,hne,hor⟩ := P405.selectedRow_spec D f.scales j v a ha
    refine pass_bits D.leaves f.scales (C+1) c' o.main x shift hX e j _ hr' hrr hwin ?_
    have hrow := (hrows a).2
    have hWP : (D.row a).width ≤ (C+1)*f.scales.P (j+1) := by nlinarith
    have hfar : ∀ g, D.leaves.node (f.scales.r j) g ≠ v →
        40*f.scales.r j < |(D.leaves.time g : ℝ) - D.leaves.time e| := by
      intro g hg
      rcases hreg.2 g with h1 | h1
      · exact absurd ((P404.regular_block D.leaves hr hR hreg g).2 h1 |>.trans hev) hg
      · exact h1
    have hclose : ∀ g, D.leaves.node (f.scales.r j) g = v →
        |(D.leaves.time g : ℝ) - D.leaves.time e| ≤ f.scales.r (j+1) := fun g hg =>
      ((P405.near_center D.leaves hr (by omega : 1 ≤ f.scales.R) hreg
        (hg.trans hev.symm)).le).trans hnear
    intro b0 hb0
    unfold wallTest at hb0
    simp only at hb0
    split_ifs at hb0 with hsrc
    · obtain rfl := Finset.mem_singleton.1 hb0
      refine ⟨D.leaves.time (D.row a).source, (hclose _ hsrc).trans (by linarith), fun q hq ha' => ?_⟩
      exact row_wall o.main (D.row a).sourceCoord hr' hrr (hclose _ hsrc)
        (hfar (D.row a).target fun h' => hne (hsrc.trans h'.symm)) hWP
        (fun t h1 h2 => (hrow t h1 h2).1) q hq ha'
    · obtain rfl := Finset.mem_singleton.1 hb0
      have htar : D.leaves.node (f.scales.r j) (D.row a).target = v := hor.resolve_left hsrc
      refine ⟨D.leaves.time (D.row a).target, (hclose _ htar).trans (by linarith), fun q hq ha' => ?_⟩
      exact row_wall o.main (D.row a).targetCoord hr' hrr (hclose _ htar)
        (hfar (D.row a).source hsrc) hWP
        (fun t h1 h2 => (hrow t (by rwa [min_comm] at h1) (by rwa [max_comm] at h2)).2) q hq ha'

end CriticalFK.P587
