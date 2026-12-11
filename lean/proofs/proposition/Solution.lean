import Target

open Matrix Finset
open scoped RealInnerProductSpace

private theorem magnitude_from_positive {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hzero : ∑ i, f i = 0) :
    ∑ i, |f i| = 2 * ∑ i ∈ (univ.filter fun i => 0 < f i), f i := by
  classical
  have h : ∀ i, |f i| = 2 * (if 0 < f i then f i else 0) - f i := by
    intro i
    by_cases hi : 0 < f i
    · rw [ite_eq_left hi, abs_of_pos hi]
      ring
    · rw [ite_eq_right hi, abs_of_nonpos (le_of_not_gt hi)]
      ring
  simp_rw [h, sum_sub_distrib, ← mul_sum, hzero, sub_zero, ← sum_filter]

private theorem sum_sq_coordinates {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (v : ι → ℝ) :
    ∑ i, (v ⬝ᵥ ⇑(b i)) ^ 2 = v ⬝ᵥ v := by
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h := b.sum_inner_mul_inner w w
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  change ∑ i, ((⇑(b i)) ⬝ᵥ v) * (v ⬝ᵥ ⇑(b i)) = v ⬝ᵥ v at h
  simpa only [dotProduct_comm (v := _) (w := v), ← pow_two] using h

private theorem local_quadratic_bound {ι : Type*} [Fintype ι] (s : Finset ι)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (I : Finset ι) :
    (∑ i ∈ I, ((∑ j ∈ s, (b i) j) ^ 2 - ∑ j ∈ s, ((b i) j) ^ 2)) ≤
      max ((s.card : ℝ) - 1) 0 := by
  classical
  by_cases hs : s = ∅
  · simp [hs]
  let d := (s.card : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
  have hd1 : 1 ≤ d := by
    change 1 ≤ (s.card : ℝ)
    exact_mod_cast (show 1 ≤ s.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
  let w : ι → ℝ := fun j => if j ∈ s then 1 else 0
  have hdot (i : ι) : w ⬝ᵥ ⇑(b i) = ∑ j ∈ s, (b i) j := by
    simp [dotProduct, w, ite_mul]
  have hnorm : w ⬝ᵥ w = d := by
    calc
      _ = ∑ j, if j ∈ s then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ s <;> simp [w, hj]
      _ = d := by
        rw [← sum_filter]
        simp [d]
  have hall : ∑ i, (∑ j ∈ s, (b i) j) ^ 2 = d := by
    simp_rw [← hdot, sum_sq_coordinates b, hnorm]
  have hpartial : ∑ i ∈ I, (∑ j ∈ s, (b i) j) ^ 2 ≤ d := by
    rw [← hall]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ i ∈ I, (1 - d⁻¹) * (∑ j ∈ s, (b i) j) ^ 2 := by
      apply sum_le_sum
      intro i _
      have hc : (∑ j ∈ s, (b i) j) ^ 2 ≤ d * ∑ j ∈ s, ((b i) j) ^ 2 := by
        simpa [d] using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun j => (b i) j))
      have hx : (∑ j ∈ s, (b i) j) ^ 2 / d ≤ ∑ j ∈ s, ((b i) j) ^ 2 :=
        (div_le_iff₀ hd).2 (by rwa [mul_comm])
      simp only [div_eq_mul_inv] at hx
      nlinarith only [hx]
    _ = (1 - d⁻¹) * ∑ i ∈ I, (∑ j ∈ s, (b i) j) ^ 2 := by rw [mul_sum]
    _ ≤ (1 - d⁻¹) * d := mul_le_mul_of_nonneg_left hpartial
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd1))
    _ = max (d - 1) 0 := by
      rw [max_eq_left (sub_nonneg.mpr hd1), sub_mul, one_mul, inv_mul_cancel₀ hd.ne']

private theorem cn_quadratic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (((G.adjMatrix ℝ) ^ 2 - G.degMatrix ℝ) *ᵥ x) =
      ∑ v : V, ((∑ j ∈ G.neighborFinset v, x j) ^ 2 - ∑ j ∈ G.neighborFinset v, (x j)^2) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, pow_two, ← mulVec_mulVec, dotProduct_mulVec]
  have hd : x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) = ∑ v, ∑ j ∈ G.neighborFinset v, (x j)^2 := by
    calc
      _ = ∑ j, ∑ v ∈ G.neighborFinset j, (x j)^2 := by
        unfold dotProduct
        apply sum_congr rfl
        intro j _
        rw [G.degMatrix_mulVec_apply, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      _ = _ := by
        simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j v]
  rw [hd]
  simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.adjMatrix_vecMul_apply,
    pow_two]
  symm
  apply sum_sub_distrib

open Classical in
private theorem cn_energy_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    cnEnergy G ≤ 2 * ∑ v, max ((G.degree v : ℝ) - 1) 0 := by
  classical
  let M := (G.adjMatrix ℝ) ^ 2 - G.degMatrix ℝ
  have hM : M.IsHermitian :=
    ((G.isHermitian_adjMatrix ℝ).pow 2).sub (G.isHermitian_degMatrix ℝ)
  have htrace : M.trace = 0 := by
    simp [Matrix.trace, M, pow_two, G.adjMatrix_mul_self_apply_self, SimpleGraph.degMatrix]
  let eig := hM.eigenvalues
  let b := hM.eigenvectorBasis
  have hsum : ∑ i, eig i = 0 := by
    have h := hM.trace_eq_sum_eigenvalues.symm
    rw [htrace] at h
    simpa [eig] using h
  let I := univ.filter fun i => 0 < eig i
  have hb (i : V) : (⇑(b i)) ⬝ᵥ (⇑(b i)) = 1 := by
    have h := (orthonormal_iff_ite.mp b.orthonormal) i i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [star_trivial] using h
  have heigen (i : V) : eig i = ∑ v : V,
      ((∑ j ∈ G.neighborFinset v, (b i) j) ^ 2 - ∑ j ∈ G.neighborFinset v, ((b i) j)^2) := by
    have hq := cn_quadratic G (⇑(b i))
    change (⇑(b i)) ⬝ᵥ (M *ᵥ ⇑(b i)) = _ at hq
    have he : M *ᵥ ⇑(b i) = eig i • ⇑(b i) := hM.mulVec_eigenvectorBasis i
    rwa [he, dotProduct_smul, smul_eq_mul, hb, mul_one] at hq
  unfold cnEnergy
  rw [dite_eq_left hM]
  change (∑ i, |eig i|) ≤ _
  rw [magnitude_from_positive eig hsum]
  change (2 : ℝ) * (∑ i ∈ I, eig i) ≤ _
  simp_rw [heigen]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun v _ => by
    simpa only [G.card_neighborFinset_eq_degree] using
      local_quadratic_bound (G.neighborFinset v) b I

open Classical in
private theorem degree_count_identity {V : Type} [Fintype V] (G : SimpleGraph V) :
    2 * ∑ v, max ((G.degree v : ℝ) - 1) 0 =
      4 * (G.edgeFinset.card : ℝ) -
        2 * ((univ.filter fun v => 0 < G.degree v).card : ℝ) := by
  classical
  have h (v : V) : max ((G.degree v : ℝ) - 1) 0 =
      (G.degree v : ℝ) - if 0 < G.degree v then 1 else 0 := by
    by_cases hp : 0 < G.degree v
    · have hd : 1 ≤ (G.degree v : ℝ) := by
        exact_mod_cast (show 1 ≤ G.degree v from hp)
      rw [max_eq_left (sub_nonneg.mpr hd), ite_eq_left hp]
    · have hz : G.degree v = 0 := by omega
      simp [hz]
  have hdeg : ∑ v, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [h, sum_sub_distrib, hdeg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro V _ G
  let R : Finset V := univ.filter fun v => 0 < G.degree v
  have hbound := cn_energy_bound G
  have hid := degree_count_identity G
  have hstrong : cnEnergy G ≤ 4 * (G.edgeFinset.card : ℝ) - 2 * (R.card : ℝ) := hid ▸ hbound
  have hweak : cnEnergy G ≤ 4 * (G.edgeFinset.card : ℝ) :=
    hstrong.trans (sub_le_self _ (by positivity))
  have hnonneg : 0 ≤ cnEnergy G := by
    unfold cnEnergy
    split
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · rfl
  refine ⟨hweak, hbound, hid, ?_⟩
  constructor
  · intro he
    have hR : R.card = 0 := by
      have hn : 0 ≤ (R.card : ℝ) := by positivity
      exact_mod_cast (show (R.card : ℝ) = 0 by linarith only [hstrong, he, hn])
    have hz (v : V) : G.degree v = 0 := by
      by_contra hne
      have hv : v ∈ R := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [card_eq_zero.mp hR] at hv
      simp at hv
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp [hz] at hsum
    simp [hsum]
  · intro h
    have he : cnEnergy G = 0 := by
      apply le_antisymm _ hnonneg
      simpa [h] using hweak
    simp [he, h]
