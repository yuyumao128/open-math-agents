import OMAReductions.R_mo_507228_R3

-- Reduction mo-507228.R3.H1.R1 of step mo-507228.R3.H1
-- Credit: @yuyumao128

/-! Reduce the successor step for k ≥ 5 to the existence of finite periodic covering tables.
Using mixed-radix digits on the free slots at r = 1, every integer in the initial interval of
length k! / π(k)! above the threshold is covered for all k ≥ 5. The remaining tail reduces
to finite periodic covering tables, split into the concrete small cases 5 ≤ k ≤ 8 (H1) and
the general regime k ≥ 9 (H2). -/

namespace OMA.R_mo_507228_R3_H1_R1

open Finset OMA.S_mo_507228 OMA.R_mo_507228_R3

/-- With s slots, digits of successive radices k, k-1, ... give a full interval
of length k! / (k-s)!. A zero leading digit uses 1 to keep every slot positive. -/
lemma factorialDigits (k s d : ℕ) (hd : d < k.descFactorial s) :
    ∃ u : Fin s → ℕ, (∀ i, u i ∣ k.factorial) ∧ ∑ i, u i = s + d := by
  induction s generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp [this]⟩
  | succ s ih =>
    have hs : s + 1 ≤ k := Nat.descFactorial_pos.mp (by omega)
    let w := k.descFactorial s
    have hw : 0 < w := Nat.descFactorial_pos.mpr (by omega)
    have hbase : d + 1 ≤ (k - s) * w := by
      rw [Nat.descFactorial_succ] at hd
      exact hd
    have digit : ∃ a b : ℕ, a ∣ k.factorial ∧ b < w ∧ a + b = d + 1 := by
      by_cases hl : d < w
      · exact ⟨1, d, one_dvd _, hl, by omega⟩
      let q := (d + 1) / w
      have hq : 0 < q := Nat.div_pos (by omega) hw
      have hq' : q ≤ k - s := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hbase)
      refine ⟨q * w, (d + 1) % w, ?_, Nat.mod_lt _ hw, ?_⟩
      · exact (Nat.mul_dvd_mul_right (Nat.dvd_factorial hq hq') w).trans
          (Nat.factorial_mul_descFactorial (show s ≤ k by omega)).dvd
      · rw [mul_comm, add_comm]
        exact Nat.mod_add_div _ _
    obtain ⟨a, b, ha, hb, hab⟩ := digit
    obtain ⟨u, hu, hu'⟩ := ih b hb
    refine ⟨Fin.cons a u, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hu j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hu']
      omega

/-- Put the complete prime powers of the run in separate slots. The other
slots can encode any increment below the falling factorial. -/
lemma runInterval {k r F : ℕ} (hr : 0 < r)
    (hF : (∏ i : Fin k, (r + i.val)) = F) (hc : F.primeFactors.card ≤ k)
    (d : ℕ) (hd : d < k.descFactorial (k - F.primeFactors.card)) :
    sumWithLcm k (k + ∑ p ∈ F.primeFactors, (p ^ F.factorization p - 1) + d) := by
  classical
  have hpos : 0 < F := by
    rw [← hF]
    exact prod_pos fun _ _ => by omega
  have hfac : k.factorial ∣ F := hF ▸ factorial_dvd_run k r
  let P := F.primeFactors
  let s := k - P.card
  obtain ⟨u, hu, hs⟩ := factorialDigits k s d hd
  let I := ↥P ⊕ Fin s
  let x : I → ℕ := Sum.elim (fun p : P => p.val ^ F.factorization p.val) u
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by
    simp [I, s, P, Nat.add_sub_of_le hc])
  have hdiv (i : I) : x i ∣ F := by
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact (hu j).trans hfac
  have hx (i : Fin k) : 0 < x (e i) := Nat.pos_of_dvd_of_pos (hdiv _) hpos
  refine ⟨r, hr, fun i => x (e i), hx, ?_, ?_⟩
  · have hp : (∑ p ∈ P, p ^ F.factorization p) =
        (∑ p ∈ P, (p ^ F.factorization p - 1)) + P.card := by
      calc
        _ = ∑ p ∈ P, (p ^ F.factorization p - 1 + 1) := by
          apply sum_congr rfl
          intro p h
          have := pow_pos (Nat.prime_of_mem_primeFactors h).pos (F.factorization p)
          omega
        _ = _ := by simp [sum_add_distrib]
    rw [e.sum_comp x, Fintype.sum_sum_type]
    change (∑ p : P, p.val ^ F.factorization p.val) + ∑ i, u i = _
    rw [sum_coe_sort P (fun p => p ^ F.factorization p), hp, hs]
    change _ = k + (∑ p ∈ P, (p ^ F.factorization p - 1)) + d
    have : P.card + s = k := Nat.add_sub_of_le hc
    omega
  · rw [hF]
    apply Nat.dvd_antisymm (lcm_dvd (fun i _ => hdiv (e i)))
    have hnz : univ.lcm (fun i => x (e i)) ≠ 0 :=
      lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
    apply (Nat.factorization_le_iff_dvd hpos.ne' hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p, hp⟩
      have hj := dvd_lcm (f := fun i => x (e i)) (mem_univ (e.symm j))
      simpa [j, x] using hj
    · have hz : F.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

lemma initialInterval (k d : ℕ)
    (hd : d < k.factorial / k.factorial.primeFactors.card.factorial) :
    sumWithLcm k (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) + d) := by
  have hc := factorial_primeFactors_card_le k
  apply runInterval Nat.one_pos (factorial_run_one k) hc
  rwa [Nat.descFactorial_eq_div (Nat.sub_le _ _), Nat.sub_sub_self hc]

lemma successorBelow (k n : ℕ) (hn : sumWithLcm k n)
    (h : n + 1 < k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
      k.factorial / k.factorial.primeFactors.card.factorial) : sumWithLcm k (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((isLeast_sumWithLcm k).2 hn)
  rw [add_assoc]
  exact initialInterval k (d + 1) (by omega)

/-- The product after removing the term at position i. -/
private def cofactor {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ univ.erase i, (r + j.val)

/-- Local conditions on multipliers c. For each small prime, one quotient
of a cofactor by its multiplier must be prime to that prime. -/
private def covers {k : ℕ} (r : ℕ) (c : Fin k → ℕ) : Prop :=
  (∀ i, c i ∣ cofactor r i) ∧
  ∀ p : ℕ, p < k → p.Prime → ∃ i, ¬ p * c i ∣ cofactor r i

/-- The cofactor test for a block of arbitrary length. A missing prime
would divide two different terms, hence also their nonzero difference. -/
lemma ofCovers {k r : ℕ} {c : Fin k → ℕ} (hr : 0 < r) (h : covers r c) :
    sumWithLcm k (∑ i, c i * (r + i.val)) := by
  let x (i : Fin k) := c i * (r + i.val)
  let F := ∏ i : Fin k, (r + i.val)
  let L := univ.lcm x
  have hF (i : Fin k) : cofactor r i * (r + i.val) = F :=
    prod_erase_mul _ (fun j : Fin k => r + j.val) (mem_univ i)
  have pos : 0 < F := prod_pos fun _ _ => by omega
  have hd (i : Fin k) : x i ∣ F :=
    (Nat.mul_dvd_mul_right (h.1 i) _).trans (hF i).dvd
  have hl : L ∣ F := lcm_dvd fun i _ => hd i
  obtain ⟨q, hq⟩ := hl
  have hquot (i : Fin k) : q * c i ∣ cofactor r i := by
    obtain ⟨v, hv⟩ : x i ∣ L := dvd_lcm (mem_univ i)
    refine ⟨v, Nat.eq_of_mul_eq_mul_right (show 0 < r + i.val by omega) ?_⟩
    rw [hF i, hq, hv]
    dsimp [x]
    ring
  have he : q = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hn
    have hpdiv (i : Fin k) : p * c i ∣ cofactor r i :=
      (Nat.mul_dvd_mul_right hpq _).trans (hquot i)
    have hpF : p ∣ F := hpq.trans (hq.symm ▸ dvd_mul_left q L : q ∣ F)
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i : Fin k => r + i.val)).mp hpF
    have hi' : p ∣ cofactor r i := (dvd_mul_right p _).trans (hpdiv i)
    obtain ⟨j, hj, hj'⟩ := (hp.prime.dvd_finsetProd_iff (fun j : Fin k => r + j.val)).mp hi'
    have hne := (mem_erase.mp hj).1
    have hlt : p < k := by
      rcases lt_or_gt_of_ne hne with hji | hij
      · have hle := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega)
          (Nat.dvd_sub hi hj')
        omega
      · have hle := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega)
          (Nat.dvd_sub hj' hi)
        omega
    obtain ⟨a, ha⟩ := h.2 p hlt hp
    exact ha (hpdiv a)
  exact ⟨r, hr, x, fun i => Nat.pos_of_dvd_of_pos (hd i) pos, rfl, by
    change L = F
    simpa [he] using hq.symm⟩

/-- A single cofactor check works along a progression. -/
lemma ray {k r M : ℕ} {c : Fin k → ℕ} (hr : 0 < r) (h : covers r c)
    (hM : ∀ i, c i ∣ M) (hpM : ∀ p : ℕ, p < k → p.Prime → ∀ i, p * c i ∣ M)
    (t : ℕ) :
    sumWithLcm k ((∑ i, c i * (r + i.val)) + M * (∑ i, c i) * t) := by
  let R := r + M * t
  have hR : R ≡ r [MOD M] := by simp [R, Nat.ModEq, Nat.add_mod]
  have hmod (i : Fin k) : cofactor R i ≡ cofactor r i [MOD M] :=
    Nat.ModEq.prod fun j _ => hR.add_right j.val
  have hh : covers R c := by
    refine ⟨fun i => ((hmod i).dvd_iff (hM i)).mpr (h.1 i), ?_⟩
    intro p hpk hp
    obtain ⟨i, hi⟩ := h.2 p hpk hp
    exact ⟨i, fun hd => hi (((hmod i).dvd_iff (hpM p hpk hp i)).mp hd)⟩
  have he : (∑ i, c i * (R + i.val)) =
      (∑ i, c i * (r + i.val)) + M * (∑ i, c i) * t := by
    rw [Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [R]; ring
  rw [← he]
  exact ofCovers (by dsimp [R]; omega) hh

/-- Finite certificate for the infinite tail. Multipliers need not be
the same for different residues, and their sums may divide a common slope. -/
lemma ofPeriod {k B D : ℕ} (hD : 0 < D)
    (base : ∀ j : Fin D, ∃ (r M : ℕ) (c : Fin k → ℕ), 0 < r ∧ covers r c ∧
      (∀ i, c i ∣ M) ∧ (∀ p : ℕ, p < k → p.Prime → ∀ i, p * c i ∣ M) ∧
      M * (∑ i, c i) ∣ D ∧ (∑ i, c i * (r + i.val)) = B + j.val)
    (n : ℕ) (hn : B ≤ n) : sumWithLcm k n := by
  let j : Fin D := ⟨(n - B) % D, Nat.mod_lt _ hD⟩
  obtain ⟨r, M, c, hr, h, hM, hpM, ⟨v, hv⟩, he⟩ := base j
  have ht := ray hr h hM hpM (v * ((n - B) / D))
  rw [he, ← mul_assoc, ← hv] at ht
  have heq : B + j.val + D * ((n - B) / D) = n := by
    dsimp [j]
    rw [add_assoc, Nat.mod_add_div]
    omega
  rwa [heq] at ht

/-- The first target beyond the factorial construction. -/
private def start (k : ℕ) : ℕ :=
  k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
    k.factorial / k.factorial.primeFactors.card.factorial

/-- A modulus divisible by p * c for every prime p < k and every c dividing (k-1)!. -/
private def modulus (k : ℕ) : ℕ :=
  (k - 1).factorial * ∏ p ∈ (k - 1).factorial.primeFactors, p

/-- A bounded arithmetic test. The slope is the sum of the multipliers.
Different residues can use different slopes dividing S. -/
private def table (k S : ℕ) : Prop :=
  ∀ j : Fin (modulus k * S),
    ∃ (r : Fin (start k + modulus k * S)) (a : Fin k → Fin (S + 1)),
      0 < r.val ∧ (∀ i, (a i).val ∣ (k - 1).factorial) ∧
      (∀ i, (a i).val ∣ cofactor r.val i) ∧
      (∀ p : Fin k, p.val.Prime → ∃ i, ¬ p.val * (a i).val ∣ cofactor r.val i) ∧
      (∑ i, (a i).val) ∣ S ∧ (∑ i, (a i).val * (r.val + i.val)) = start k + j.val

lemma successorOfTable {k S : ℕ} (hS : 0 < S) (ht : table k S)
    (n : ℕ) (hn : sumWithLcm k n) : sumWithLcm k (n + 1) := by
  by_cases h : n + 1 < start k
  · exact successorBelow k n hn h
  have hm : 0 < modulus k := Nat.mul_pos (Nat.factorial_pos _)
    (prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  refine ofPeriod (Nat.mul_pos hm hS) ?_ _ (Nat.le_of_not_gt h)
  intro j
  obtain ⟨r, a, hr, ha, hc, hp, hs, he⟩ := ht j
  refine ⟨r.val, modulus k, fun i => (a i).val, hr, ⟨hc, ?_⟩, ?_, ?_,
    Nat.mul_dvd_mul_left _ hs, he⟩
  · exact fun p hpk => hp ⟨p, hpk⟩
  · exact fun i => (ha i).trans (dvd_mul_right _ _)
  · intro p hpk hprime i
    have hpf : p ∈ (k - 1).factorial.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_factorial.mpr (by omega),
        Nat.factorial_ne_zero _⟩
    rw [mul_comm]
    exact Nat.mul_dvd_mul (ha i) (dvd_prod_of_mem (fun p => p) hpf)

lemma ofTables (ht : ∀ k : ℕ, 5 ≤ k → ∃ S : ℕ, 0 < S ∧ table k S) :
    OMA.R_mo_507228_R3.H1 := by
  intro k n hk hn
  obtain ⟨S, hS, hs⟩ := ht k hk
  exact successorOfTable hS hs n hn

/-- The factorials of the lengths on the two sides divide the cofactor. -/
lemma sides {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    i.val.factorial * (k - 1 - i.val).factorial ∣ cofactor r i := by
  let m := k - 1 - i.val
  have he : cofactor r i = r.ascFactorial i.val * (r + i.val.succ).ascFactorial m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < r + i.val by omega)
    change (r + i.val) * (∏ j ∈ univ.erase i, (r + j.val)) = _
    rw [mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i),
      Fin.prod_univ_eq_prod_range (fun j => r + j), ← Nat.ascFactorial_eq_prod_range,
      ← mul_assoc, ← Nat.ascFactorial_succ, Nat.ascFactorial_mul_ascFactorial,
      show i.val.succ + m = k by dsimp [m]; omega]
  rw [he]
  exact Nat.mul_dvd_mul (Nat.factorial_dvd_ascFactorial _ _) (Nat.factorial_dvd_ascFactorial _ _)

/-- When one term is a multiple of the modulus, every small prime must
be accounted for at that index. This forces a large coefficient. -/
lemma forced {k r : ℕ} {c : Fin k → ℕ} (hr : 0 < r) (h : covers r c)
    (hc : ∀ j, c j ∣ (k - 1).factorial) (i : Fin k) (hi : modulus k ∣ r + i.val) :
    i.val.factorial * (k - 1 - i.val).factorial ∣ c i := by
  obtain ⟨w, hw⟩ := h.1 i
  have cp : (k - 1).factorial.Coprime w := by
    apply Nat.coprime_of_dvd
    intro p hp hd hw'
    have hpk := hp.dvd_factorial.mp hd
    have hil := i.isLt
    obtain ⟨j, hj⟩ := h.2 p (by omega) hp
    apply hj
    by_cases he : i = j
    · subst j
      rw [hw, mul_comm p]
      exact Nat.mul_dvd_mul_left _ hw'
    · have hpf := Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.factorial_ne_zero _⟩
      have hm : c j * p ∣ modulus k :=
        Nat.mul_dvd_mul (hc j) (dvd_prod_of_mem (fun p => p) hpf)
      rw [mul_comm]
      exact (hm.trans hi).trans (dvd_prod_of_mem (fun a : Fin k => r + a.val)
        (mem_erase.mpr ⟨he, mem_univ _⟩))
  have ht := sides hr i
  rw [hw] at ht
  exact (cp.coprime_dvd_left (Nat.factorial_mul_factorial_dvd_factorial
    (show i.val ≤ k - 1 by omega))).dvd_of_dvd_mul_right ht

/-- Existence of a finite periodic covering table for the small cases 5 ≤ k ≤ 8. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 8 → ∃ S : ℕ, 0 < S ∧
  let st := k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
    k.factorial / k.factorial.primeFactors.card.factorial
  let M := (k - 1).factorial * ∏ p ∈ (k - 1).factorial.primeFactors, p
  ∀ j : Fin (M * S),
    ∃ (r : Fin (st + M * S)) (a : Fin k → Fin (S + 1)),
      0 < r.val ∧ (∀ i, (a i).val ∣ (k - 1).factorial) ∧
      (∀ i, (a i).val ∣ ∏ l ∈ Finset.univ.erase i, (r.val + l.val)) ∧
      (∀ p : Fin k, p.val.Prime → ∃ i, ¬ p.val * (a i).val ∣ ∏ l ∈ Finset.univ.erase i, (r.val + l.val)) ∧
      (∑ i, (a i).val) ∣ S ∧ (∑ i, (a i).val * (r.val + i.val)) = st + j.val

/-- Existence of a finite periodic covering table for all k ≥ 9. -/
def H2 : Prop := ∀ k : ℕ, 9 ≤ k → ∃ S : ℕ, 0 < S ∧
  let st := k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
    k.factorial / k.factorial.primeFactors.card.factorial
  let M := (k - 1).factorial * ∏ p ∈ (k - 1).factorial.primeFactors, p
  ∀ j : Fin (M * S),
    ∃ (r : Fin (st + M * S)) (a : Fin k → Fin (S + 1)),
      0 < r.val ∧ (∀ i, (a i).val ∣ (k - 1).factorial) ∧
      (∀ i, (a i).val ∣ ∏ l ∈ Finset.univ.erase i, (r.val + l.val)) ∧
      (∀ p : Fin k, p.val.Prime → ∃ i, ¬ p.val * (a i).val ∣ ∏ l ∈ Finset.univ.erase i, (r.val + l.val)) ∧
      (∑ i, (a i).val) ∣ S ∧ (∑ i, (a i).val * (r.val + i.val)) = st + j.val

theorem main : H1 → H2 → OMA.R_mo_507228_R3.H1 := by
  intro h1 h2
  apply ofTables
  intro k hk
  by_cases h8 : k ≤ 8
  · exact h1 k hk h8
  · exact h2 k (by omega)

end OMA.R_mo_507228_R3_H1_R1
