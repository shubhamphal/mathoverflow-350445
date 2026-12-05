module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Determinantal Formulas for Bounded Shifted Plane Partitions

We resolve MathOverflow Question 350445 (Sam Hopkins, 2020) negatively and classify two-row and
row-separated binomial determinants for bounded shifted plane partitions `SPP^m(lam)`:

1. Product formula for `|SPP^m((a))|` and universal Stembridge Pfaffian formula.
2. Row-separated `l × l` determinants exist (`l ≥ 2, m ≥ 1`) iff `m = 1` (Hessenberg formula);
   unit-slope two-row ones require `m = 0`.
3. Two-row `|SPP^m(a, b)|` is a `2 × 2` complex ridge/binomial determinant iff `m ≤ 2` (cubic
   `4 p^3 - 117 p^2 + 783 p - 1458` at `m = 2`), and a real or `ℤ`-affine binomial determinant iff
   `m = 1`, disproving Question 350445 at `(l, m) = (2, 2)`.
4. Bordered `(m + 3) × (m + 3)` binomial determinant, `m + 2` lower bound, and pairwise ridge
   Pfaffian obstruction for all `l ≥ 2` and `m ≥ 6⌈l/2⌉ - 5`.
-/

noncomputable section
open Finset BigOperators Polynomial Matrix
private abbrev j0 {α} [CommGroupWithZero α] (a : α) {b : α} := mul_div_cancel₀ a (b := b)
private abbrev j1:=@MvPolynomial.eval_C
private abbrev j2:=@MvPolynomial.eval_X
private abbrev q4:=@Complex.ofReal_im
private abbrev q5:=@Complex.ofReal_re
private abbrev q6:=@Complex.I_im
private abbrev q7:=@Complex.I_re
private abbrev ad {m n α}:=@Matrix.transpose m n α
private abbrev ae {a b : Prop}:=@Or.resolve_left a b
private abbrev af {a b : Prop}:=@Or.resolve_right a b
private abbrev ag:=@Matrix.det_mul
private abbrev au:=@Matrix.mul_one
private abbrev ax:=@Matrix.mul_assoc
private abbrev ay:=@Matrix.vecMul_one
private abbrev az:=@Matrix.zero_vecMul
private abbrev aC:=@Polynomial.natDegree_zero
private abbrev aE:=@Polynomial.natDegree_X
private abbrev aG:=@Polynomial.coeff_zero
private abbrev aH:=@Polynomial.coeff_X_pow_mul'
private abbrev aQ:=@Polynomial.derivative_mul
private abbrev a9:=@Fin.succAbove_last
private abbrev bm:=@Nat.add_sub_cancel
private abbrev bP:=@Int.cast_mul
private abbrev bQ:=@Int.cast_sum
private abbrev bR:=@Nat.cast_add
private abbrev bS:=@Nat.cast_mul
private abbrev bV:=@List.length_take
private abbrev bZ:=@List.take_take
private abbrev b3:=@List.take_append_drop
private abbrev b7:=@List.nil_append
private abbrev cg:=@pow_succ
private abbrev cm:=@neg_one_mul
private abbrev cs:=@sub_zero
private abbrev cx:=@Polynomial.eval_mul
private abbrev cy:=@Polynomial.eval_add
private abbrev cz:=@Polynomial.eval_sub
private abbrev cC:=@Polynomial.eval_pow
private abbrev cG:=@Polynomial.eval_one
private abbrev cH:=@Polynomial.eval_zero
private abbrev cI:=@Polynomial.coeff_C_mul
private abbrev cJ:=@Polynomial.coeff_X_pow
private abbrev cK:=@Polynomial.coeff_add
private abbrev cL:=@Polynomial.coeff_sub
private abbrev cP:=@Polynomial.coeff_natDegree
private abbrev cT:=@Polynomial.aeval_eq_sum_range
private abbrev cW:=@Polynomial.eval_eq_sum_range
private abbrev cZ:=@Polynomial.aeval_C
private abbrev c4:=@Polynomial.leadingCoeff_mul
private abbrev c5:=@Polynomial.leadingCoeff_C
private abbrev c6:=@Polynomial.natDegree_pow
private abbrev da:=@MvPolynomial.aeval_X
private abbrev db:=@MvPolynomial.coeff_C_mul
private abbrev dc:=@MvPolynomial.coeff_sum
private abbrev de:=@MvPolynomial.algebraMap_eq
private abbrev df:=@MvPolynomial.X_pow_eq_monomial
private abbrev dg:=@MvPolynomial.coeff_monomial
private lemma mv_ca {σ R} [CommSemiring R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp
private lemma mv_c0 {σ R} [CommSemiring R] (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := by
  simp
private lemma mv_mm {σ R} [CommSemiring R] (m n : σ →₀ ℕ) (a b : R) :
    (MvPolynomial.monomial m a : MvPolynomial σ R) * MvPolynomial.monomial n b =
      MvPolynomial.monomial (m + n) (a * b) := AddMonoidAlgebra.single_mul_single ..
private abbrev dm:=@Matrix.mul_apply
private abbrev dp:=@Matrix.det_fin_two
private abbrev dr:=@Matrix.det_fin_two_of
private abbrev dt:=@Matrix.submatrix_submatrix
private abbrev dH:=@sum_range_succ
private abbrev dI:=@sum_range_zero
private abbrev dK:=@prod_range_succ
private abbrev dL:=@prod_range_zero
private abbrev dV:=@Nat.cast_one
private abbrev dW:=@Nat.cast_zero
private abbrev dX:=@Nat.cast_ofNat
private abbrev dZ:=@Nat.choose_zero_right
private abbrev d5:=@Int.cast_natCast
private abbrev ef:=@map_add
private abbrev eh:=@map_mul
private abbrev en:=@one_mul
private abbrev eo:=@mul_one
private abbrev eu:=@add_zero
private abbrev ev:=@zero_add
private abbrev eF:=@mul_assoc
private abbrev eG:=@mul_comm
private abbrev eH:=@add_comm
private abbrev eI:=@mul_add
private abbrev eL:=@div_eq_mul_inv
private abbrev eO:=@Algebra.smul_def
private abbrev eP:=@Polynomial.natDegree_comp
private abbrev eQ:=@Polynomial.natDegree_X_add_C
private abbrev eX:=@Matrix.vecMul_vecMul
private abbrev fg:=@mem_insert
private abbrev fh:=@mem_singleton
private abbrev fr:=@mul_sum
private abbrev fs:=@sum_mul
private abbrev ft:=@sum_comm
private abbrev fv:=@sum_sub_distrib
private abbrev fE:=@Nat.card_eq_fintype_card
private abbrev fT:ℂ →+* MvPolynomial (Fin 2) ℂ:=MvPolynomial.C
private abbrev fW:Fin 2 → MvPolynomial (Fin 2) ℂ:=MvPolynomial.X
private abbrev fX {R S₁ σ} [CommSemiring R] [CommSemiring S₁] [Algebra R S₁]:=@MvPolynomial.aeval R
  S₁ σ _ _ _
private abbrev fY {n}:=@Fin.succ n
private abbrev f0 {n}:=@Fin.cast n
private abbrev f4 {l m n o α}:=@Matrix.fromBlocks l m n o α
private abbrev gd {α β}:=@Filter.Tendsto α β
private abbrev gf {α} [Preorder α]:=@Filter.atTop α _
private abbrev gg {α β} [Preorder α] [Preorder β]:=@StrictMono α β _ _
private abbrev gh:=@Or.inl
private abbrev gi:=@Or.inr
private abbrev gj:=@Finset.mem_univ
private abbrev gk:=@Polynomial.coeff_eq_zero_of_natDegree_lt
private abbrev gl:=@Polynomial.natDegree_C_mul
private abbrev gm {R} [Semiring R] {p : Polynomial R}:=(@Polynomial.leadingCoeff_ne_zero R _ p).mpr
private abbrev gn {R} [AddGroupWithOne R] [CharZero R] {n : ℕ}:=(@Nat.cast_ne_zero R _ _ n).mpr
private abbrev go:=@Nat.factorial_ne_zero
private abbrev gp:=@Nat.sub_lt_left_of_lt_add
private abbrev gq:=@mul_ne_zero
private lemma gr {M₀} [MonoidWithZero M₀] [NoZeroDivisors M₀] (n : ℕ) {a : M₀} :
  a≠0->a^n≠0:=pow_ne_zero n
private abbrev gs:=@eq_zero_of_pow_eq_zero
private abbrev gu:=@eq_of_sub_eq_zero
private abbrev gv:=@mul_left_cancel₀
private abbrev gw:=@mul_right_cancel₀
private abbrev gA:=@le_trans
private abbrev gB:=@lt_of_lt_of_le
private abbrev gC:=@lt_of_le_of_lt
private abbrev gD:=@le_max_left
private abbrev gE:=@le_max_right
private abbrev gF:=@Finset.sum_congr
private lemma gH {α β} (f : α → β) {a₁ a₂ : α} : a₁=a₂->f a₁=f a₂:=congr_arg f
private abbrev gI:=@Fin.ext
private abbrev gJ:=@Fin.strictMono_succAbove
private abbrev gK:=@Fin.exists_succAbove_eq
private abbrev gL:=@Fin.succAbove_ne
private abbrev gN:=@Fin.succAbove_of_castSucc_lt
private abbrev gO:=@Fin.succAbove_of_le_castSucc
private abbrev gP:=@Int.toNat_of_nonneg
private lemma gQ {m n : ℕ} : m < n->m∈range n:=mem_range.mpr
private lemma gR {M₀} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a*b=0->a=0\/b=
  0:=mul_eq_zero.mp
private lemma gS {G} [AddGroup G] {a b : G} : a-b=0->a=b:=sub_eq_zero.mp
private abbrev gW:=@inv_ne_zero
private abbrev gX:=@Subtype.ext
private abbrev gY:=@Prod.ext
private abbrev gZ:=@False.elim
private abbrev g9:=@Nat.lt_of_succ_lt
private abbrev hC:=@Nat.lt_succ_self
private abbrev hE:=@Nat.cast_nonneg
private abbrev hI:=@Nat.min_le_left
private abbrev hO:=@Nat.add_sub_of_le
private abbrev h9:=@Polynomial.eq_C_of_natDegree_eq_zero
private abbrev ib:=@Polynomial.natDegree_mul
private abbrev ij:=@lt_or_gt_of_ne
private abbrev il:=@Fin.elim0
private abbrev io:=@Finset.sum_eq_single
private abbrev ip:=@le_refl
private abbrev iq:=@le_of_lt
private abbrev ir:=@congr_fun
private abbrev iw:=@Nat.zero_le
private abbrev ix:=@abs_nonneg
private lemma iy {G₀} [GroupWithZero G₀] {a : G₀} : a≠0->IsUnit a:=isUnit_iff_ne_zero.mpr
private abbrev iz:=@dvd_mul_of_dvd_left
private abbrev iA:=@dvd_mul_of_dvd_right
private abbrev iB:=@Filter.eventually_ge_atTop
private abbrev iC:=@mul_le_mul_of_nonneg_right
private abbrev iD:=@Fin.ne_of_val_ne
private abbrev iE:=@Polynomial.monic_X_add_C
private lemma iF {α} [DecidableEq α] {a : α} {s : Multiset α} :
  a∈s.toFinset->a∈s:=Multiset.mem_toFinset.mp
private abbrev iG:=@Nat.ne_of_gt
private lemma iJ {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} : a∈s.filter p->a∈s/\p
  a:=mem_filter.mp
private lemma iK {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} : a∈s/\p a->a∈s.filter
  p:=mem_filter.mpr
private lemma iL {x : ℕ × ℕ} {n : ℕ} : x∈Finset.antidiagonal n->x.1+x.2=n:=mem_antidiagonal.mp
private abbrev iO:=@Matrix.det_fin_two
private abbrev iQ:=@mul_nonneg
private abbrev i9:=@Equiv.Perm.sign
private lemma jc {n a b} {ha : a < n} {hb : b < n} : a < b->(⟨a,ha⟩:Fin n) < ⟨b,
  hb⟩:=Fin.mk_lt_mk.mpr
private lemma jd {n a b} {ha : a < n} {hb : b < n} : a≤b->(⟨a,ha⟩:Fin n)≤⟨b,hb⟩:=Fin.mk_le_mk.mpr
private lemma je {m n : ℕ} : m∈range n->m < n:=mem_range.mp
private abbrev jf:=@absurd
private abbrev jh:=@Polynomial.natDegree_le_of_dvd
private abbrev jm:=@Finset.sum_bij
private abbrev jo:=@Matrix.mul_nonsing_inv
private abbrev jp:=@Polynomial.leadingCoeff_comp
private abbrev jq:=@Matrix.det_of_isUpperTriangular
private abbrev jr:=@Polynomial.as_sum_range_C_mul_X_pow
private abbrev js {n i j}:=(@Fin.castSucc_lt_castSucc_iff n i j).mpr
private abbrev jt:=@Nat.le_mul_of_pos_left
private abbrev ju:=@Fin.snoc_castSucc
private abbrev jB:=@div_ne_zero
private abbrev jC:=@div_mul_cancel₀
private abbrev jD:=@mul_inv_cancel₀
private abbrev jE:=@eq_div_iff
private abbrev jG:=@Fin.val_ne_of_ne
private abbrev jI:=@Equiv.swap
private abbrev jJ:=@Nat.card_congr
private abbrev jL:=@Polynomial.funext
private abbrev jN:=@Nat.lt_succ_of_le
private abbrev jS {α M} [Zero M]:=@Finsupp.single α M _
private abbrev jT:=@Polynomial.mem_roots
private abbrev jU:=@Polynomial.natDegree_X_add_C
private abbrev jX:=@Finset.card_le_card
private abbrev j3:=@Fintype.sum_eq_add
private abbrev j4:=@Matrix.det_succ_row_zero
private abbrev j5:=@Matrix.det_succ_column_zero
private abbrev j6:=@Matrix.det_succ_row
private abbrev j9:=@Matrix.det_of_isLowerTriangular
private abbrev kp:=@Finsupp.single_eq_of_ne
private abbrev kv:=@Fin.castSucc_lt_last
private abbrev ky:=@Fin.sum_univ_succ
private abbrev kE:=@Complex.ext
private abbrev kK:=@Nat.le_add_right
private abbrev kQ:=@Finite.of_injective
private abbrev kR:=@Fintype.ofFinite
private abbrev kW:=@inv_mul_cancel₀
private abbrev kZ:=@pow_dvd_pow
private abbrev k6:=@sum_filter_add_sum_filter_not
private abbrev k9:=@sum_neg_distrib
private abbrev lf:=MvPolynomial (Fin 2) ℂ
private abbrev lg:=Polynomial ℂ
private abbrev lj:=ℂ × ℂ
private abbrev lk:=ℤ × ℤ
private abbrev lm:=Fin 2
private abbrev lp:=List Bool
private def ly (n k : ℤ) : ℤ :=if k<0 then 0
 else (∏r∈range k.toNat,(n-(r:ℤ)))/(Nat.factorial k.toNat:ℤ)
private lemma lz (n k : ℕ) :
 (∏r∈range k,((n:ℤ)-(r:ℤ)))=(n.choose k:ℤ)*(k.factorial:ℤ):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[dK,ih];by_cases hkn:k < n
  · have O:((n:ℤ)-(k:ℤ))=((n-k:ℕ):ℤ):=by omega
    have Z:n.choose (k+1)*(k+1)=n.choose k*(n-k):=by
     have h1:=Nat.add_one_mul_choose_eq n k;have h2:=Nat.choose_succ_right_eq n k;linarith[h2]
    have h:(k+1).factorial=(k+1)*k.factorial:=Nat.factorial_succ k
    have o:(n.choose k:ℤ)*(k.factorial:ℤ)*((n-k:ℕ):ℤ) =
     ((n.choose k*(n-k):ℕ):ℤ)*(k.factorial:ℤ):=by push_cast;ring
    rw[O,o,<-Z,h];push_cast;ring
  · have hle:n≤k:=(by omega);by_cases a0:n=k
    · subst a0;simp[Nat.choose_succ_self]
    · have L:n < k:=by omega
      simp[Nat.choose_eq_zero_of_lt L,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt L)]
private lemma lC (a k : ℕ) :
 (∏r∈range k,(-((a+1:ℕ):ℤ)-(r:ℤ))) =(-1:ℤ)^k*((a+k).choose k:ℤ)*(k.factorial:ℤ):=by
 have o:(∏r∈range k,(((a+k:ℕ):ℤ)-((k-1-r:ℕ):ℤ))) =∏r∈range k,(((a+k:ℕ):ℤ)-(r:ℤ)):=by
  simpa using (prod_range_reflect (fun r=>(((a+k:ℕ):ℤ)-(r:ℤ))) k)
 have h:(∏r∈range k,(-((a+1:ℕ):ℤ)-(r:ℤ))) =(-1:ℤ)^k*∏r∈range k,(((a+k:ℕ):ℤ)-(r:ℤ)):=by
  rw[<-o];have h2:(-1:ℤ)^k*∏r∈range k,(((a+k:ℕ):ℤ)-((k-1-r:ℕ):ℤ)) =
   ∏r∈range k,((-1:ℤ)*(((a+k:ℕ):ℤ)-((k-1-r:ℕ):ℤ))):=by
   rw[prod_mul_distrib];simp
  rw[h2];refine prod_congr rfl fun r hr=> ?_;have hrk:r < k:=je hr;omega
 rw[h,lz (a+k) k];ring
private lemma lD (n : ℤ) (k : ℕ) :
 (∏r∈range k,(n-(r:ℤ)))=ly n (k:ℤ)*(k.factorial:ℤ):=by
 have h:(k.factorial:ℤ)≠0:=gn (go k)
 have o:(k.factorial:ℤ)∣∏r∈range k,(n-(r:ℤ)):=by
  by_cases hn:0≤n
  · lift n to ℕ using hn
    rw[lz];exact dvd_mul_left _ _
  · obtain⟨a,rfl⟩:∃a:ℕ,n= -((a+1:ℕ):ℤ):=⟨(-n-1).toNat,by omega⟩;rw[lC];exact dvd_mul_left _ _
 unfold ly;have hk:¬((k:ℤ)<0):=(by omega);simp only[hk,↓reduceIte,Int.toNat_natCast]
 exact(Int.ediv_mul_cancel o).symm
private lemma lE (n k : ℤ) (hk : k < 0) : ly n k=0:=by simp[ly,hk]
private lemma lF (n : ℤ) : ly n 0=1:=by simp[ly]
private lemma lG (n k : ℕ) :
 ly (n:ℤ) (k:ℤ)=(n.choose k:ℤ):=by
 have h:(k.factorial:ℤ)≠0:=gn (go k);apply gw h;rw[<-lD,lz]
private lemma lI (a k : ℕ) :
 ly (-((a+1:ℕ):ℤ)) (k:ℤ)=(-1:ℤ)^k*((a+k).choose k:ℤ):=by
 have h:(k.factorial:ℤ)≠0:=gn (go k);apply gw h;rw[<-lD,lC]
private lemma lJ (s : ℤ) :
 ly (-1+s) s=if s=0 then 1 else 0:=by
 by_cases hs:s<0
 · have h:s≠0:=(by omega);simp[h,lE _ _ hs]
 · by_cases h0:s=0
   · subst h0;simp[ly]
   · obtain⟨k,rfl⟩:∃k:ℕ,s=((k+1:ℕ):ℤ):=⟨(s-1).toNat,by omega⟩;have h:((k+1:ℕ):ℤ)≠0:=by omega
     have o:(-1:ℤ)+((k+1:ℕ):ℤ)=(k:ℤ):=(by omega);rw[if_neg h,o,lG];simp[Nat.choose_succ_self]
private lemma lK (n k : ℤ) (hne : ¬ (n = -1 ∧ k = 0)) :
 ly (n+1) k=ly n k+ly n (k-1):=by
 by_cases hk:k<0
 · simp[lE _ _ hk,lE _ _ (show k-1<0 by omega)]
 · by_cases Z:k=0
   · subst Z;simp[lF,lE _ (-1) (by omega)]
   · obtain⟨j,rfl⟩:∃j:ℕ,k=((j+1:ℕ):ℤ):=⟨(k-1).toNat,by omega⟩;have O:((j+1:ℕ):ℤ)-1=(j:ℤ):=by omega
     rw[O];have h:((j+1).factorial:ℤ)≠0 :=gn (go _);apply gw h;rw[<-lD,add_mul,<-lD]
     have a0:((j+1).factorial:ℤ)=((j+1:ℕ):ℤ)*(j.factorial:ℤ):=by exact_mod_cast Nat.factorial_succ j
     have o:ly n (j:ℤ)*((j+1).factorial:ℤ) =(ly n (j:ℤ)*(j.factorial:ℤ))*((j+1:ℕ):ℤ):=by rw[a0];ring
     rw[o,<-lD]
     have L:(∏r∈range (j+1),(n+1-(r:ℤ))) =(n+1)*∏r∈range j,(n-(r:ℤ)):=by
      rw[prod_range_succ'];have h1:n+1-((0:ℕ):ℤ)=n+1:=(by ring);rw[h1,eG];congr 1
      refine prod_congr rfl fun r _ => ?_
      push_cast;ring
     rw[L,dK];push_cast;ring
private lemma lL {K : Type*} [Field K] [CharZero K] (n : ℤ) (k : ℕ) :
 (ly n (k:ℤ):K) =(∏r∈range k,((n:K)-(r:K)))/(k.factorial:K):=by
 have o:(k.factorial:K)≠0:=gn (go k);rw[jE o];have h:=gH (Int.cast (R:=K)) (lD n k)
 simpa using h.symm
private def lM (K : Type*) [Field K] [CharZero K] (k : ℕ) :
 Polynomial K :=
 C ((k.factorial:K)⁻¹)*∏r∈range k,(X-C (r:K))
private lemma lN {K : Type*} [Field K] [CharZero K] (k : ℕ) (x : K) :
 (lM K k).eval x=(∏r∈range k,(x-(r:K)))/(k.factorial:K):=by
 simp[lM,eval_prod,div_eq_inv_mul]
private lemma lO {K : Type*} [Field K] [CharZero K] (k : ℕ) (n : ℤ) :
 (lM K k).eval (n:K)=(ly n (k:ℤ):K):=by
 rw[lN,lL]
private lemma lP (K : Type*) [Field K] [CharZero K] (k : ℕ) :
 (lM K k).natDegree=k:=by
 unfold lM;have hc:((k.factorial:K)⁻¹)≠0 :=gW (gn (go k))
 rw[gl hc,Polynomial.natDegree_prod_of_monic]
 · trans ∑ _r ∈ range k, 1
   · exact Finset.sum_congr rfl fun r _ =>Polynomial.natDegree_X_sub_C (r:K)
   · simp
 · intro r _;exact Polynomial.monic_X_sub_C (r:K)
private lemma lQ (K : Type*) [Field K] [CharZero K] (k : ℕ) :
 (lM K k).leadingCoeff=(k.factorial:K)⁻¹ :=by
 unfold lM
 have h:(∏r∈range k,(X-C (r:K))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ =>Polynomial.monic_X_sub_C (r:K)
 rw[c4,c5,h.leadingCoeff,eo]
private def lT {l : ℕ} (h mu : Fin l → ℕ) (i j : ℕ) : Prop :=∃hi:i < l,mu ⟨i,hi⟩≤j/\j < h ⟨i,hi⟩
private def lW {l : ℕ} (O mu : Fin l → ℕ) (m : ℕ) (pi : ℕ → ℕ → ℕ) : Prop :=
 (∀i j:ℕ,¬lT O mu i j->pi i j=0) /\(∀i j:ℕ,lT O mu i j->pi i j≤m) /\(∀(i:Fin l) (L Z:ℕ),
  mu i≤L->L≤Z->Z < O i->pi i.1 Z≤pi i.1 L) /\
 (∀(h o:Fin l) (j:ℕ),h ≤ o->mu h≤j->j < O h->mu o≤j->j < O o ->pi o.1 j≤pi h.1 j)
private abbrev lX {l : ℕ} (h mu : Fin l → ℕ) (m : ℕ) : Type :=
 { pi:ℕ->ℕ->ℕ//lW h mu m pi }
private def lY (p q : lk) (w : lp) : Prop :=
 p.1+((w.count false:ℕ):ℤ)=q.1 /\p.2+((w.count true:ℕ):ℤ)=q.2
private abbrev lZ (p q : lk) : Type :=
 { w:lp//lY p q w }
private def l0 (pt : lk) (b : Bool) : lk :=if b then (pt.1,pt.2+1) else (pt.1+1,pt.2)
private def l4 : lk->lp->lk
 | pt,[]=>pt
 | pt,b :: bs=>l4 (l0 pt b) bs
private lemma l5 (pt : lk) (w : lp) :
 l4 pt w=(pt.1+((w.count false:ℕ):ℤ),pt.2+((w.count true:ℕ):ℤ)):=by
 induction w generalizing pt with
 | nil=>simp[l4]
 | cons b bs ih =>cases b<;>simp[l4,l0,ih]<;>omega
private lemma l6 (pt : lk) (u v : lp) :
 l4 pt (u ++ v)=l4 (l4 pt u) v:=by
 induction u generalizing pt with
 | nil=>rfl
 | cons b bs ih=>exact ih (l0 pt b)
private def l7 : lk->lp->List lk
 | pt,[]=>[pt]
 | pt,b :: bs=>pt :: l7 (l0 pt b) bs
private lemma l8 (pt : lk) (w : lp) (v : lk) :
 v∈l7 pt w↔∃k:ℕ,k≤w.length/\l4 pt (w.take k)=v:=by
 induction w generalizing pt with
 | nil =>
  simp only[l7,List.mem_singleton,List.length_nil,Nat.le_zero,l4,List.take_nil]
  exact⟨fun h=>⟨0,rfl,h.symm⟩,fun⟨_,_,h⟩=>h.symm⟩
 | cons b bs ih =>
  simp only[l7,List.mem_cons,List.length_cons];constructor
  · rintro(rfl|h)
    · exact⟨0,iw _,rfl⟩
    · obtain⟨k,L,o⟩:=(ih (l0 pt b)).mp h;exact⟨k+1,Nat.succ_le_succ L,o⟩
  · rintro⟨k,L,o⟩
    cases k with
    | zero=>exact gh o.symm
    | succ k =>exact gi ((ih (l0 pt b)).mpr ⟨k,Nat.le_of_succ_le_succ L,o⟩)
private lemma l9 (pt : lk) (w : lp) (k : ℕ) (L : k ≤ w.length) :
 (l4 pt (w.take k)).1+(l4 pt (w.take k)).2=pt.1+pt.2+(k:ℤ):=by
 induction w generalizing pt k with
 | nil =>have o:k=0:=Nat.le_zero.mp L;subst o;simp[l4]
 | cons b bs ih =>
  cases k with
  | zero=>simp[l4]
  | succ k =>
   have h:=ih (l0 pt b) k (Nat.le_of_succ_le_succ L)
   cases b<;>simp only[List.take_succ_cons,l4,l0,Bool.false_eq_true,↓reduceIte] at h ⊢<;>omega
private lemma ma (p q : lk) :
 (Nat.card (lZ p q):ℤ) =if p.1≤q.1 /\p.2≤q.2 then
   (((q.1-p.1).toNat+(q.2-p.2).toNat).choose (q.2-p.2).toNat:ℤ)
  else 0:=by
 classical
 have o:∀u:lp,u.count false+u.count true=u.length:=by
  intro u
  induction u with
  | nil=>simp
  | cons b bs ih=>cases b<;>simp<;>omega
 by_cases h:p.1≤q.1 /\p.2≤q.2
 · rw[if_pos h];set dx:ℕ:=(q.1-p.1).toNat;set Z:ℕ:=(q.2-p.2).toNat
   let S:Finset (Finset (Fin (dx+Z))):=powersetCard Z univ
   have a8:∀u:lp,(univ.filter fun idx:Fin u.length=>u[idx.1]=true).card=u.count true:=by
    intro u
    induction u with
    | nil=>simp
    | cons b bs ih =>
     let t:Finset (Fin (bs.length+1)) :=univ.filter fun idx:Fin (bs.length+1)=>(b :: bs)[idx.1]=true
     let t':Finset (Fin bs.length) :=univ.filter fun idx:Fin bs.length=>bs[idx.1]=true
     have a0:t=(if b=true then {(0:Fin (bs.length+1))} else ∅) ∪
      t'.map ⟨fY,Fin.succ_injective _⟩:=by
      ext idx;refine Fin.cases ?_ ?_ idx
      · cases b<;>simp[t]
      · intro j;cases b<;>simp[t,t',Fin.succ_ne_zero]
     change t.card=(b :: bs).count true;rw[a0,card_union_of_disjoint,card_map]
     · change _ + (univ.filter fun idx:Fin bs.length=>bs[idx.1]=true).card= _;rw[ih];cases b
       · simp
       · simp;omega
     · cases b<;>simp
   have an:∀(n:ℕ) (t:Finset (Fin n)),
    (List.ofFn fun idx:Fin n=>if idx∈t then true else false).count true=t.card:=by
    intro n
    induction n with
    | zero=>intro t;simp[Finset.eq_empty_of_isEmpty t]
    | succ n ih =>
     intro t;rw[List.ofFn_succ,List.count_cons];let t':Finset (Fin n):=univ.filter fun i:Fin
      n=>i.succ∈t
     have a0:t=(if (0:Fin (n+1))∈t then {0} else ∅) ∪ t'.map ⟨fY,Fin.succ_injective n⟩:=by
      ext x;refine Fin.cases ?_ ?_ x
      · by_cases h0:(0:Fin (n+1))∈t<;>simp[h0]
      · intro j;by_cases h0:(0:Fin (n+1))∈t<;>simp[h0,t',Fin.succ_ne_zero]
     have ak:t.card=(if (0:Fin (n+1))∈t then 1 else 0)+t'.card:=by
      rw[a0,card_union_of_disjoint,card_map]
      · by_cases h0:(0:Fin (n+1))∈t<;>simp[h0]
      · by_cases h0:(0:Fin (n+1))∈t<;>simp[h0]
     have aj:(List.ofFn fun i:Fin n=>if i.succ∈t then true else false) =
      (List.ofFn fun i:Fin n=>if i∈t' then true else false):=by
      congr 1;funext i;simp[t']
     rw[ak,aj,ih t'];by_cases h0:(0:Fin (n+1))∈t
     · simp[h0];omega
     · simp[h0]
   let O:lZ p q->S:=fun x =>⟨univ.filter fun idx:Fin (dx+Z)=>x.1.getD idx.1 false=true,by
     rw[mem_powersetCard];refine⟨subset_univ _,?_⟩;have ah:x.1.count false=dx:=by have:=x.2.1;omega
     have a7:x.1.count true=Z:=(by have:=x.2.2;omega);have a3:x.1.length=dx+Z:=by have:=o x.1;omega
     have a5:=a8 x.1;rw[<-a7,<-a5]
     refine Finset.card_bij (fun a _ =>(⟨a.1,by have:=a.2;omega⟩:Fin x.1.length)) ?_ ?_ ?_
     · intro a ha;have ai:x.1.getD a.1 false=true:=(iJ ha).2
       have al:a.1 < x.1.length:=by have:=a.2;omega
       simp only[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem al,Option.getD_some] at ai
       exact iK ⟨gj _,ai⟩
     · intro ar _ aq _ ao;exact gI (by simpa using gH Fin.val ao)
     · intro b hb;have ap:x.1[b.1]=true:=(iJ hb).2
       refine⟨⟨b.1,by have:=b.2;omega⟩,iK ⟨gj _,?_⟩,gI rfl⟩
       simp[List.getD_eq_getElem?_getD,ap]⟩
   let L:S->lZ p q:=fun s =>⟨List.ofFn fun idx:Fin (dx+Z)=>if idx∈s.1 then true else false,by
     have a6:s.1.card=Z:=(mem_powersetCard.mp s.2).2
     have a7 : (List.ofFn fun idx:Fin (dx+Z) =>if idx∈s.1 then true else false).count true=Z:=by
      rw[an,a6]
     have ah : (List.ofFn fun idx:Fin (dx+Z) =>if idx∈s.1 then true else false).count false=dx:=by
      have a3:(List.ofFn fun idx:Fin (dx+Z) =>
       if idx∈s.1 then true else false).length=dx+Z:=List.length_ofFn
      have:=o (List.ofFn fun idx:Fin (dx+Z) =>if idx∈s.1 then true else false);omega
     exact⟨by rw[ah];omega,by rw[a7];omega⟩⟩
   have a4:lZ p q≃S :=
    {toFun:=O
     invFun:=L
     left_inv:=fun x=>by
      apply gX
      have ah:x.1.count false=dx:=by have:=x.2.1;omega
      have a7:x.1.count true=Z:=(by have:=x.2.2;omega);have a3:x.1.length=dx+Z:=by have:=o x.1;omega
      refine List.ext_getElem (by simp[L,a3]) fun i hi1 am=> ?_
      simp only[L,O,List.getElem_ofFn,mem_filter,gj,true_and,
       List.getD_eq_getElem?_getD,List.getElem?_eq_getElem am,Option.getD_some]
      cases x.1[i]<;>simp
     right_inv:=fun s=>by
      apply gX;ext idx;simp[O,L] }
   rw[jJ a4,fE,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
 · rw[if_neg h]
   have:IsEmpty (lZ p q):=⟨fun x=>by
    have h1:=x.2.1;have h2:=x.2.2;exact h ⟨by omega,by omega⟩⟩
   simp[Nat.card_of_isEmpty]
private lemma mb (p q : lk) : Finite (lZ p q):=by
 by_cases h:p.1≤q.1 /\p.2≤q.2
 · have o:0 < Nat.card (lZ p q):=by
    have hc:=ma p q;rw[if_pos h] at hc
    have hch:0<((q.1-p.1).toNat+(q.2-p.2).toNat).choose (q.2-p.2).toNat :=
     Nat.choose_pos (Nat.le_add_left _ _)
    omega
   exact Nat.finite_of_card_ne_zero (iG o)
 · have:IsEmpty (lZ p q):=⟨fun x=>h ⟨by have:=x.2.1;omega,by have:=x.2.2;omega⟩⟩;infer_instance
private def mc (h O : lk) (L o : lp) : Prop :=∀v:lk,v∈l7 h L->v∈l7 O o->False
private def md {l : ℕ} (A B : Fin l → lk) : Type :=
 Σ σ:Equiv.Perm (Fin l),∀j:Fin l,lZ (A j) (B (σ j))
private def me {l : ℕ} (A B : Fin l → lk) (t : md A B) : Prop :=
 ∀j₁ j₂:Fin l,j₁ < j₂->mc (A j₁) (A j₂) (t.2 j₁).1 (t.2 j₂).1
private lemma mf (p q v : lk) (w : lp) (L : lY p q w)
 (k : ℕ) (_hk : k ≤ w.length) (o : l4 p (w.take k) = v) :
 lY p v (w.take k)/\lY v q (w.drop k):=by
 have h1:lY p v (w.take k):=by rw[l5] at o;exact⟨gH Prod.fst o,gH Prod.snd o⟩
 have h2:lY v q (w.drop k):=by
  have h:=l6 p (w.take k) (w.drop k);rw[b3,o,l5,l5] at h
  exact⟨by have:=gH Prod.fst h;have:=L.1;omega,by have:=gH Prod.snd h;have:=L.2;omega⟩
 exact⟨h1,h2⟩
private lemma mg (p v q : lk) (o h : lp) (Z : lY p v o) (O : lY v q h) :
 lY p q (o ++ h):=by
 have L:=l6 p o h;rw[l5,l5,l5] at L;exact⟨by have:=gH Prod.fst L;have:=Z.1;have:=O.1;omega,
  by have:=gH Prod.snd L;have:=Z.2;have:=O.2;omega⟩
private lemma mh (a0 L a3 a4 : lk) (Z o : lp) (a6 : lY a0 a3 Z) (a5 : lY L a4 o)
 (b8 : L.1 ≤ a0.1) (b6 : a0.2 ≤ L.2) (hb1 : a3.1 ≤ a4.1) (hb2 : a4.2 ≤ a3.2) :
 ¬mc a0 L Z o:=by
 intro a7;let SE:lk->Prop:=fun v=>∃u∈l7 L o,u.1≤v.1 /\v.2≤u.2
 have ai:SE a0:=⟨L,(l8 L o L).mpr ⟨0,iw _,rfl⟩,b8,b6⟩
 have ak:∀k:ℕ,k < Z.length ->SE (l4 a0 (Z.take k))->SE (l4 a0 (Z.take (k+1))):=by
  intro k hk ⟨u,hu,ao,aw⟩
  have aW:u≠l4 a0 (Z.take k):=fun aZ =>a7 u ((l8 a0 Z u).mpr ⟨k,iq hk,aZ.symm⟩) hu
  set v:=l4 a0 (Z.take k)
  have al:l4 a0 (Z.take (k+1))=l0 v Z[k]:=(by rw[List.take_succ_eq_append_getElem hk,l6];rfl);rw[al]
  cases hb:Z[k]
  · exact⟨u,hu,by simp[l0];omega,by simpa[l0] using aw⟩
  · by_cases hlt:v.2 < u.2
    · exact⟨u,hu,by simpa[l0] using ao,by simp[l0];omega⟩
    · have aj:v.2=u.2:=by omega
      have ar:u.1 < v.1:=by
       rcases eq_or_lt_of_le ao with av|h
       · exact jf (gY av aj.symm) aW
       · exact h
      obtain⟨m,hm,aP⟩:=(l8 L o u).mp hu
      have aO:∀d:ℕ,∀O:ℕ,O+d=o.length ->(l4 L (o.take O)).1 < v.1 ->v.2≤(l4 L (o.take O)).2 ->
       SE (v.1,v.2+1):=by
       intro d
       induction d with
       | zero =>
        intro O am h1 _
        have aJ:l4 L (o.take O)=a4:=by
         have an:O=o.length:=(by omega);rw[an,List.take_length,l5];exact gY a5.1 a5.2
        rw[aJ] at h1
        have hvb:v.1≤a3.1:=(by have aA:=(mf a0 a3 v Z a6 k (iq hk) rfl).2;have:=aA.1;omega);omega
       | succ d ih =>
        intro O am h1 h2;have a8:O < o.length:=by omega
        have aq:l4 L (o.take (O+1))=l0 (l4 L (o.take O)) o[O]:=by
         rw[List.take_succ_eq_append_getElem a8,l6];simp[l4]
        cases hbw:o[O]
        · have b9:(l4 L (o.take (O+1))).1≤v.1:=by
           rw[aq,hbw];simp[l0];omega
          have aS:v.2≤(l4 L (o.take (O+1))).2:=by rw[aq,hbw];simp[l0];omega
          rcases eq_or_lt_of_le b9 with aI|aB
          · rcases eq_or_lt_of_le aS with aF|aX
            · exact gZ (a7 v ((l8 a0 Z v).mpr ⟨k,iq hk,rfl⟩) ((l8 L o v).mpr ⟨O+1,by omega,
                gY aI aF.symm⟩))
            · exact⟨l4 L (o.take (O+1)),(l8 L o _).mpr ⟨O+1,by omega,rfl⟩,by omega,by omega⟩
          · exact ih (O+1) (by omega) aB aS
        · refine⟨l4 L (o.take (O+1)),(l8 L o _).mpr ⟨O+1,by omega,rfl⟩,?_,?_⟩
          · rw[aq,hbw];simp[l0];omega
          · rw[aq,hbw];simp[l0];omega
      simpa[l0] using aO (o.length-m) m (by omega) (by rw[aP];exact ar)
       (by rw[aP];omega)
 have aN:∀k:ℕ,k≤Z.length->SE (l4 a0 (Z.take k)):=by
  intro k hk
  induction k with
  | zero=>simpa[l4] using ai
  | succ k ih=>exact ak k (Nat.lt_of_succ_le hk) (ih (iq (Nat.lt_of_succ_le hk)))
 obtain⟨u,hu,ao,aw⟩:=aN Z.length (ip _)
 have ah:l4 a0 (Z.take Z.length)=a3:=by rw[List.take_length,l5,a6.1,a6.2]
 rw[ah] at ao aw;obtain⟨m,hm,rfl⟩:=(l8 L o u).mp hu;have ap:=(mf L a4 _ o a5 m hm rfl).2
 have aU:(l4 L (o.take m)).1≤a4.1:=by have:=ap.1;omega
 have aT:(l4 L (o.take m)).2≤a4.2:=(by have:=ap.2;omega);have aj:(l4 L (o.take m)).2=a3.2:=by omega
 have aR:a4.2=a3.2:=(by omega);have b4:(o.drop m).count true=0:=by have:=ap.2;omega
 have aD:a3∈l7 L o:=by
  let d:ℕ:=(a3.1-(l4 L (o.take m)).1).toNat
  have aK:m+d ≤ o.length:=by
   have hcf:((o.drop m).count false:ℤ)=a4.1-(l4 L (o.take m)).1:=by have:=ap.1;omega
   have hdl:(o.drop m).length=o.length-m:=List.length_drop
   have b5:(o.drop m).count false≤(o.drop m).length:=List.count_le_length;omega
  refine(l8 L o a3).mpr ⟨m+d,aK,?_⟩
  have aV:o.take (m+d)=o.take m ++ (o.drop m).take d :=List.take_add;rw[aV,l6,l5]
  have aL:((o.drop m).take d).count true=0:=by
   have hle:((o.drop m).take d).count true≤(o.drop m).count true:=by
    have aA:o.drop m=(o.drop m).take d ++ (o.drop m).drop d :=
     (List.take_append_drop d (o.drop m)).symm
    conv_rhs=>rw[aA,List.count_append]
    omega
   omega
  have aM:((o.drop m).take d).count false=d:=by
   have aY:((o.drop m).take d).length=d:=by rw[bV,List.length_drop];omega
   have hb:∀z:lp,z.count false+z.count true=z.length:=by
    intro z;induction z with
    | nil=>simp
    | cons b bs ih=>cases b<;>simp<;>omega
   have:=hb ((o.drop m).take d);omega
  rw[aL,aM];exact gY (by omega) (by omega)
 exact a7 a3 ((l8 a0 Z a3).mpr ⟨Z.length,ip _,ah⟩) aD
private lemma mi {m : ℕ} {α : Type*} [LinearOrder α] {f g : Fin m → α} (hf : gg f) (hg : gg g)
 (hr : Set.range f = Set.range g) : f=g:=by
 have L:∀{u v:Fin m->α},gg u->gg v ->Set.range u⊆Set.range v->∀i:Fin m,v i≤u i:=by
  intro u v hu hv h ⟨i,hi⟩
  induction i with
  | zero =>obtain⟨j,Z⟩:=h ⟨⟨0,hi⟩,rfl⟩;rw[<-Z];exact hv.monotone (jd (iw j.1))
  | succ i ih =>
   obtain⟨j,Z⟩:=h ⟨⟨i+1,hi⟩,rfl⟩;rw[<-Z]
   have o:v ⟨i,g9 hi⟩ < v j:=by rw[Z];exact gC (ih (g9 hi)) (hu (jc (hC i)))
   have O:i < j.1:=hv.lt_iff_lt.mp o;exact hv.monotone (jd (Nat.succ_le_of_lt O))
 funext i;exact le_antisymm (L hg hf hr.symm.subset i) (L hf hg hr.subset i)
private lemma mj {A B : ℕ} {f : Fin A → Fin B} (h : gg f) :
 ∀k:Fin A,k.1≤(f k).1
 | ⟨0,_⟩=>iw _
 | ⟨k+1,hk⟩ =>
  have h1:=mj h ⟨k,g9 hk⟩;have h2:(f ⟨k,g9 hk⟩).1<(f ⟨k+1,hk⟩).1 :=h (jc (hC k))
  Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)
private lemma mh1_ml1 {l : ℕ} (A B : Fin l → lk) [Fintype (md A B)]
 [DecidablePred fun t : md A B => ¬me A B t] :
 (∑ t ∈ (univ : Finset (md A B)).filter (fun t => ¬me A B t), (i9 t.1 : ℤ)) = 0 := by
 let be:=(univ : Finset (md A B)).filter fun t=>¬me A B t
 classical
 let Z:md A B->Finset lk:=fun t =>
  (univ.biUnion fun o:Fin l=>(l7 (A o) (t.2 o).1).toFinset).filter fun v =>∃o L:Fin l,o < L /\
    v∈l7 (A o) (t.2 o).1 /\v∈l7 (A L) (t.2 L).1
 have bc:∀t∈be,(Z t).Nonempty:=by
  intro t ht;have cQ:¬me A B t:=(iJ ht).2
  have cU:∃o L:Fin l,o < L/\∃v,v∈l7 (A o) (t.2 o).1 /\v∈l7 (A L) (t.2 L).1:=by
   by_contra cw;apply cQ;intro o L aY v aM aW;exact cw ⟨o,L,aY,v,aM,aW⟩
  obtain⟨o,L,aY,v,aM,aW⟩:=cU
  refine⟨v,iK ⟨mem_biUnion.mpr ⟨o,gj _,List.mem_toFinset.mpr aM⟩,o,L,aY,aM,aW⟩⟩
 let a3:lk->ℤ ×ₗ ℤ:=fun v=>toLex (v.1+v.2,v.1)
 have am:Function.Injective a3:=by
  intro bv bu h;have h':(bv.1+bv.2,bv.1)=(bu.1+bu.2,bu.1):=gH ofLex h
  exact gY (gH Prod.snd h') (by
   have h1:=gH Prod.fst h';have h2:=gH Prod.snd h';omega)
 let a8:∀t,t∈be->lk:=fun t ht =>
  (mem_image.mp (min'_mem ((Z t).image a3) ((bc t ht).image a3))).choose
 have O:∀t (ht:t∈be),a8 t ht∈Z t /\∀u∈Z t,a3 (a8 t ht)≤a3 u:=by
  intro t ht;have hm:=(mem_image.mp (min'_mem ((Z t).image a3) ((bc t ht).image a3))).choose_spec
  refine⟨hm.1,fun u hu=> ?_⟩
  rw[hm.2];exact min'_le _ _ (mem_image_of_mem a3 hu)
 have ah:∀(pt:lk) (w:lp) (v:lk),v∈l7 pt w ->let k:=(v.1+v.2-pt.1-pt.2).toNat
  k≤w.length/\l4 pt (w.take k)=v:=by
  intro pt w v hv;obtain⟨bG,bq,bF⟩:=(l8 pt w v).mp hv;have hs:=l9 pt w bG bq;rw[bF] at hs
  have ck:(v.1+v.2-pt.1-pt.2).toNat=bG:=(by omega);dsimp only;rw[ck];exact⟨bq,bF⟩
 have aJ:∀(a7 aI v:lk) (ai aj:lp) (a0 a4:ℕ),a0≤ai.length->a4≤aj.length ->
  l4 a7 (ai.take a0)=v->l4 aI (aj.take a4)=v ->l7 a7 (ai.take a0 ++ aj.drop a4) =
   l7 a7 (ai.take a0) ++ (l7 v (aj.drop a4)).tail:=by
  intro a7 _ v ai aj a0 a4 _ _ aM _
  have cv:∀(p:lk) (b6 bf:lp),l7 p (b6 ++ bf) =l7 p b6 ++ (l7 (l4 p b6) bf).tail:=by
   intro p b6 bf
   induction b6 generalizing p with
   | nil =>cases bf<;>simp[l7,l4]
   | cons b bs ih =>simp[l7,l4,ih (l0 p b)]
  rw[cv,aM]
 have a6:∀(a7 aI v:lk) (ai aj:lp) (a0 a4:ℕ),a0≤ai.length->a4≤aj.length ->
  l4 a7 (ai.take a0)=v->l4 aI (aj.take a4)=v ->∀u,(u∈l7 a7 (ai.take a0 ++ aj.drop a4) ↔
   u∈l7 a7 (ai.take a0)\/u∈l7 v (aj.drop a4)):=by
  intro a7 aI v ai aj a0 a4 bp bY aM aW u;rw[aJ a7 aI v ai aj a0 a4 bp bY aM aW,List.mem_append]
  have bI:v∈l7 a7 (ai.take a0) :=(l8 a7 (ai.take a0) v).mpr
    ⟨a0,by simp[bp],by rwa[bZ,Nat.min_self]⟩
  cases hd:aj.drop a4 with
  | nil =>
   simp only[l7,List.tail_cons,List.not_mem_nil,or_false,List.mem_singleton]
   exact⟨fun h=>gh h,fun h=>h.elim id fun h'=>h'▸bI⟩
  | cons b bs =>
   simp only[l7,List.tail_cons,List.mem_cons];constructor
   · rintro(h|h)
     · exact gh h
     · exact gi (gi h)
   · rintro(h|rfl|h)
     · exact gh h
     · exact gh bI
     · exact gi h
 let b8:∀(t:md A B) (v:lk) (o L:Fin l),v∈l7 (A o) (t.2 o).1->v∈l7 (A L) (t.2 L).1 ->
  md A B:=fun t v o L aM aW =>
  let a0:ℕ:=(v.1+v.2-(A o).1-(A o).2).toNat;let a4:ℕ:=(v.1+v.2-(A L).1-(A L).2).toNat
  have aN:=ah (A o) (t.2 o).1 v aM;have aZ:=ah (A L) (t.2 L).1 v aW
  have bN:=mf (A o) (B (t.1 o)) v (t.2 o).1 (t.2 o).2 a0 aN.1 aN.2
  have bM:=mf (A L) (B (t.1 L)) v (t.2 L).1 (t.2 L).2 a4 aZ.1 aZ.2
  ⟨t.1*jI o L,fun j =>if c9:j=o then
    ⟨(t.2 o).1.take a0 ++ (t.2 L).1.drop a4,by
     simpa[c9,Equiv.Perm.mul_apply,Equiv.swap_apply_left] using
      mg (A o) v (B (t.1 L)) _ _ bN.1 bM.2⟩
   else if c8:j=L then
    ⟨(t.2 L).1.take a4 ++ (t.2 o).1.drop a0,by
     simpa[c8,Equiv.Perm.mul_apply,Equiv.swap_apply_right] using
      mg (A L) v (B (t.1 o)) _ _ bM.1 bN.2⟩
   else
    ⟨(t.2 j).1,by
     simpa[Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne c9 c8] using (t.2 j).2⟩⟩
 have bw:∀(t:md A B) (v:lk) (o L:Fin l) (aM:v∈l7 (A o) (t.2 o).1) (aW:v∈l7 (A L) (t.2 L).1)
  (j:Fin l),((b8 t v o L aM aW).2 j).1 =if j=o then
    (t.2 o).1.take (v.1+v.2-(A o).1-(A o).2).toNat ++(t.2 L).1.drop (v.1+v.2-(A L).1-(A L).2).toNat
   else if j=L then
    (t.2 L).1.take (v.1+v.2-(A L).1-(A L).2).toNat ++(t.2 o).1.drop (v.1+v.2-(A o).1-(A o).2).toNat
   else (t.2 j).1:=fun t v o L aM aW j=>by
  dsimp only[b8];by_cases h1:j=o
  · rw[dif_pos h1,if_pos h1]
  · rw[dif_neg h1,if_neg h1];by_cases h2:j=L
    · rw[dif_pos h2,if_pos h2]
    · rw[dif_neg h2,if_neg h2]
 let inv:∀t,t∈be->md A B:=fun t ht =>let v:=a8 t ht
  have cD:=(iJ (O t ht).1).2;let s1:Finset (Fin l):=univ.filter fun j=>v∈l7 (A j) (t.2 j).1
  have bA:s1.Nonempty:=by obtain⟨o,_,_,h1,_⟩:=cD;exact⟨o,iK ⟨gj _,h1⟩⟩
  let o:Fin l:=s1.min' bA;let s2:Finset (Fin l):=s1.filter fun j=>o < j
  have bo:s2.Nonempty:=by
   obtain⟨a,b,aF,ha,hb⟩:=cD;have cR:o≤a:=min'_le s1 a (iK ⟨gj _,ha⟩)
   exact⟨b,iK ⟨iK ⟨gj _,hb⟩,gC cR aF⟩⟩
  let L:Fin l:=s2.min' bo
  b8 t v o L (iJ (min'_mem s1 bA)).2
   (iJ (iJ (min'_mem s2 bo)).1).2
 have al:∀(t:md A B) (ht:t∈be) (v:lk) (o L:Fin l),a8 t ht=v ->
  (∀hs:(univ.filter fun j:Fin l=>v∈l7 (A j) (t.2 j).1).Nonempty,
   (univ.filter fun j:Fin l=>v∈l7 (A j) (t.2 j).1).min' hs=o) ->
  (∀hs:((univ.filter fun j:Fin l=>v∈l7 (A j) (t.2 j).1).filter fun j=>o < j).Nonempty,
   ((univ.filter fun j:Fin l=>v∈l7 (A j) (t.2 j).1).filter fun j=>o < j).min' hs=L) ->
  (inv t ht).1=t.1*jI o L /\∀j:Fin l,((inv t ht).2 j).1 =if j=o then
    (t.2 o).1.take (v.1+v.2-(A o).1-(A o).2).toNat ++(t.2 L).1.drop (v.1+v.2-(A L).1-(A L).2).toNat
   else if j=L then
    (t.2 L).1.take (v.1+v.2-(A L).1-(A L).2).toNat ++(t.2 o).1.drop (v.1+v.2-(A o).1-(A o).2).toNat
   else (t.2 j).1:=by
  rintro t ht _ o L rfl c9 c8;let av:=univ.filter fun j:Fin l=>a8 t ht∈l7 (A j) (t.2 j).1
  have ao:av.Nonempty:=by obtain⟨a,_,_,ha,_⟩:=(iJ (O t ht).1).2;exact⟨a,iK ⟨gj _,ha⟩⟩
  have b9:(av.filter fun j=>av.min' ao < j).Nonempty:=by
   obtain⟨a,b,aF,ha,hb⟩:=(iJ (O t ht).1).2
   exact⟨b,iK ⟨iK ⟨gj _,hb⟩,gC (min'_le av a (iK ⟨gj _,ha⟩)) aF⟩⟩
  have e1:av.min' ao=o:=c9 ao
  have e2:(av.filter fun j=>av.min' ao < j).min' b9=L:=by
   have cq:(av.filter fun j=>av.min' ao < j)=(av.filter fun j=>o < j):=by simp only[e1]
   have bO:(av.filter fun j=>o < j).Nonempty:=cq▸b9
   have:(av.filter fun j=>av.min' ao < j).min' b9 =(av.filter fun j=>o < j).min' bO:=by congr 1
   exact this.trans (c8 bO)
  refine⟨by change t.1*jI (av.min' ao) _ = _;rw[e2,e1],fun j=> ?_⟩
  have bU:=bw t (a8 t ht) (av.min' ao) ((av.filter fun x=>av.min' ao < x).min' b9)
   (iJ (min'_mem av ao)).2
   (iJ (iJ (min'_mem _ b9)).1).2 j
  change ((inv t ht).2 j).1= _ at bU;rw[bU,e2,e1]
 have aP:∀t (ht:t∈be),let v:=a8 t ht
  let s1:Finset (Fin l):=univ.filter fun j=>v∈l7 (A j) (t.2 j).1
  have bA:s1.Nonempty:=by obtain⟨o,_,_,h1,_⟩:=(iJ (O t ht).1).2;exact⟨o,iK ⟨gj _,h1⟩⟩
  let o:=s1.min' bA;let s2:=s1.filter fun j=>o < j
  have bo:s2.Nonempty:=by
   obtain⟨a,b,aF,ha,hb⟩:=(iJ (O t ht).1).2
   exact⟨b,iK ⟨iK ⟨gj _,hb⟩,gC (min'_le s1 a (iK ⟨gj _,ha⟩)) aF⟩⟩
  let L:=s2.min' bo
  ∃(bK:inv t ht∈be),a8 (inv t ht) bK=v /\(∀j:Fin l,v∈l7 (A j) ((inv t ht).2 j).1 ↔
    v∈l7 (A j) (t.2 j).1) /\
   o≠L:=by
  intro t ht;let v:=a8 t ht;have c3:=O t ht
  let s1:Finset (Fin l):=univ.filter fun j=>v∈l7 (A j) (t.2 j).1
  have bA:s1.Nonempty:=by obtain⟨a,_,_,ha,_⟩:=(iJ c3.1).2;exact⟨a,iK ⟨gj _,ha⟩⟩
  let o:Fin l:=s1.min' bA;let s2:Finset (Fin l):=s1.filter fun j=>o < j
  have bo:s2.Nonempty:=by
   obtain⟨a,b,aF,ha,hb⟩:=(iJ c3.1).2;exact⟨b,iK ⟨iK ⟨gj _,hb⟩,gC (min'_le s1 a (iK ⟨gj _,ha⟩)) aF⟩⟩
  let L:Fin l:=s2.min' bo;have b4:o < L:=(iJ (min'_mem s2 bo)).2
  let a0:ℕ:=(v.1+v.2-(A o).1-(A o).2).toNat;let a4:ℕ:=(v.1+v.2-(A L).1-(A L).2).toNat
  have aM:v∈l7 (A o) (t.2 o).1:=(iJ (min'_mem s1 bA)).2
  have aW:v∈l7 (A L) (t.2 L).1 :=(iJ (iJ (min'_mem s2 bo)).1).2;have aN:=ah (A o) (t.2 o).1 v aM
  have aZ:=ah (A L) (t.2 L).1 v aW;have bz:=(al t ht v o L rfl (fun _ =>rfl) (fun _ =>rfl)).2
  have aB:∀u,u∈l7 (A o) ((inv t ht).2 o).1 ↔
   u∈l7 (A o) ((t.2 o).1.take a0)\/u∈l7 v ((t.2 L).1.drop a4):=by
   intro u;have bb:((inv t ht).2 o).1=(t.2 o).1.take a0 ++ (t.2 L).1.drop a4:=by simpa using bz o
   rw[bb];exact a6 (A o) (A L) v (t.2 o).1 (t.2 L).1 a0 a4 aN.1 aZ.1 aN.2 aZ.2 u
  have aA:∀u,u∈l7 (A L) ((inv t ht).2 L).1 ↔
   u∈l7 (A L) ((t.2 L).1.take a4)\/u∈l7 v ((t.2 o).1.drop a0):=by
   intro u;have aR:L≠o:=ne_of_gt b4
   have bb:((inv t ht).2 L).1=(t.2 L).1.take a4 ++ (t.2 o).1.drop a0:=by simpa[aR] using bz L
   rw[bb];exact a6 (A L) (A o) v (t.2 L).1 (t.2 o).1 a4 a0 aZ.1 aN.1 aZ.2 aN.2 u
  have an:∀j,j≠o->j≠L ->((inv t ht).2 j).1=(t.2 j).1:=by intro j h1 h2;simpa[h1,h2] using bz j
  have aq:∀u j,u∈l7 (A j) ((inv t ht).2 j).1 ->
   ∃j',(j'=j\/(j∈({o,L} : Finset (Fin l))/\j'∈({o,L} : Finset (Fin l)))) /\u∈l7 (A j') (t.2
    j').1:=by
   have ap:∀(pt:lk) (w:lp) (k:ℕ) (u:lk),k≤w.length->u∈l7 pt (w.take k)->u∈l7 pt w:=by
    intro pt w k u hk hu;obtain⟨r,hr,rfl⟩:=(l8 pt (w.take k) u).mp hu;rw[bV] at hr
    refine(l8 pt w _).mpr ⟨r,by omega,?_⟩
    rw[bZ,Nat.min_eq_left (by omega)]
   have ar:∀(pt:lk) (w:lp) (k:ℕ) (u:lk),k≤w.length->l4 pt (w.take k)=v ->
    u∈l7 v (w.drop k)->u∈l7 pt w:=by
    intro pt w k u hk cF hu;obtain⟨r,hr,rfl⟩:=(l8 v (w.drop k) u).mp hu;rw[List.length_drop] at hr
    refine(l8 pt w _).mpr ⟨k+r,by omega,?_⟩
    rw[List.take_add,l6,cF]
   intro u j hu;by_cases h1:j=o
   · subst h1;rcases (aB u).mp hu with h|h
     · exact⟨o,gh rfl,ap _ _ _ _ aN.1 h⟩
     · exact⟨L,gi ⟨by simp,by simp⟩,ar _ _ _ _ aZ.1 aZ.2 h⟩
   · by_cases h2:j=L
     · subst h2;rcases (aA u).mp hu with h|h
       · exact⟨L,gh rfl,ap _ _ _ _ aZ.1 h⟩
       · exact⟨o,gi ⟨by simp,by simp⟩,ar _ _ _ _ aN.1 aN.2 h⟩
     · rw[an j h1 h2] at hu;exact⟨j,gh rfl,hu⟩
  have aw:v∈l7 (A o) ((inv t ht).2 o).1 :=(aB v).mpr (gi ((l8 v _ v).mpr ⟨0,iw _,rfl⟩))
  have aO:v∈l7 (A L) ((inv t ht).2 L).1 :=(aA v).mpr (gi ((l8 v _ v).mpr ⟨0,iw _,rfl⟩))
  have aU:inv t ht∈be :=iK ⟨gj _,fun cf=>cf o L b4 v aw aO⟩;refine⟨aU,?_,?_,ne_of_lt b4⟩
  · have bH:v∈Z (inv t ht) :=iK ⟨mem_biUnion.mpr ⟨o,gj _,List.mem_toFinset.mpr aw⟩,o,L,b4,aw,aO⟩
    have cj:a3 (a8 (inv t ht) aU)≤a3 v :=(O (inv t ht) aU).2 v bH
    have ci:∀u∈Z (inv t ht),a3 v≤a3 u:=by
     intro u hu;obtain⟨a,b,aF,ha,hb⟩:=(iJ hu).2;obtain⟨a',cA,cB⟩:=aq u a ha
     obtain⟨b',ct,cu⟩:=aq u b hb;by_cases aT:a'=b'
     · have cc:a=o/\b=L:=by
        rcases cA with rfl|⟨bk,bt⟩<;>rcases ct with rfl|⟨bj,br⟩
        · exact jf aT (ne_of_lt aF)
        · subst aT;simp only[fg,fh] at bj br
          rcases bj with rfl|rfl<;>rcases br with rfl|rfl <;>
           first|exact jf rfl (ne_of_lt aF) | exact⟨rfl,rfl⟩|omega
        · subst aT;simp only[fg,fh] at bk bt
          rcases bk with rfl|rfl<;>rcases bt with rfl|rfl <;>
           first|exact jf rfl (ne_of_lt aF) | exact⟨rfl,rfl⟩|omega
        · simp only[fg,fh] at bk bj;rcases bk with rfl|rfl<;>rcases bj with rfl|rfl
          · exact jf rfl (ne_of_lt aF)
          · exact⟨rfl,rfl⟩
          · exact jf b4 (not_lt_of_gt aF)
          · exact jf rfl (ne_of_lt aF)
       rcases cc with ⟨rfl,rfl⟩
       have aL:∀(w:lp) (aV:lk),aV∈l7 v w->aV=v\/v.1+v.2 < aV.1+aV.2:=by
        intro w aV bJ;obtain⟨r,hr,rfl⟩:=(l8 v w aV).mp bJ
        cases r with
        | zero=>exact gh rfl
        | succ r =>have hs:=l9 v w (r+1) hr;exact gi (by omega)
       have bB:u=v\/v.1+v.2 < u.1+u.2:=by
        rcases (aB u).mp ha with h1|h1
        · rcases (aA u).mp hb with h2|h2
          · have ca:u∈Z t:=by
             have cE:u∈l7 (A o) (t.2 o).1:=by
              obtain⟨r,hr,rfl⟩:=(l8 _ _ u).mp h1;rw[bV] at hr
              exact(l8 _ _ _).mpr ⟨r,by omega,by rw[bZ,Nat.min_eq_left (by omega)]⟩
             have cM:u∈l7 (A L) (t.2 L).1:=by
              obtain⟨r,hr,rfl⟩:=(l8 _ _ u).mp h2;rw[bV] at hr
              exact(l8 _ _ _).mpr ⟨r,by omega,by rw[bZ,Nat.min_eq_left (by omega)]⟩
             exact iK ⟨mem_biUnion.mpr ⟨o,gj _,List.mem_toFinset.mpr cE⟩,o,L,b4,cE,cM⟩
            exact gh (am (le_antisymm (by
             obtain⟨r,hr,rfl⟩:=(l8 _ _ u).mp h1;rw[bV] at hr
             have hs:=l9 (A o) ((t.2 o).1.take a0) r (by simp[hr])
             have cN:=l9 (A o) (t.2 o).1 a0 aN.1;rw[aN.2] at cN
             rcases eq_or_lt_of_le (show r≤a0 by omega) with rfl|hrl
             · rw[bZ,Nat.min_self,aN.2]
             · refine iq (Prod.Lex.lt_iff.mpr (gh ?_))
               dsimp only[a3,ofLex_toLex];omega)
             (c3.2 u ca)))
          · exact aL _ u h2
        · exact aL _ u h1
       rcases bB with rfl|aY
       · exact ip _
       · exact iq (Prod.Lex.lt_iff.mpr (gh aY))
     · have ca:u∈Z t:=by
        rcases ij aT with aY|co
        · exact iK ⟨mem_biUnion.mpr ⟨a',gj _,List.mem_toFinset.mpr cB⟩,a',b',aY,cB,cu⟩
        · exact iK ⟨mem_biUnion.mpr ⟨b',gj _,List.mem_toFinset.mpr cu⟩,b',a',co,cu,cB⟩
       exact c3.2 u ca
    exact am (le_antisymm cj (ci _ (O (inv t ht) aU).1))
  · intro j;by_cases h1:j=o
    · subst h1;exact⟨fun _ =>aM,fun _ =>aw⟩
    · by_cases h2:j=L
      · subst h2;exact⟨fun _ =>aW,fun _ =>aO⟩
      · rw[an j h1 h2]
 refine sum_involution inv ?_ ?_ ?_ ?_
 · intro t ht;obtain⟨_,_,_,ch⟩:=aP t ht;have cb:(inv t ht).1=t.1*jI _ _ :=rfl
   rw[cb,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap ch];simp
 · intro t ht _;obtain⟨_,_,_,ch⟩:=aP t ht;intro bF
   have bg:∀{a b:Fin l},a≠b->t.1*jI a b≠t.1:=fun {a b} aF h=>by
    have h2:jI a b=1:=mul_left_cancel (h.trans (mul_one t.1).symm)
    have h3:=Equiv.Perm.congr_fun h2 a;rw[Equiv.swap_apply_left,Equiv.Perm.one_apply] at h3
    exact aF h3.symm
   exact bg ch (gH Sigma.fst bF)
 · intro t ht;exact(aP t ht).1
 · intro t ht;obtain⟨bK,cO,bT,bW⟩:=aP t ht;let v:=a8 t ht
   let s1:Finset (Fin l):=univ.filter fun j=>v∈l7 (A j) (t.2 j).1
   let bd:Finset (Fin l):=univ.filter fun j=>v∈l7 (A j) ((inv t ht).2 j).1
   have a5:bd=s1:=by ext j;simp[s1,bd,v,bT j]
   have aK:s1.Nonempty:=by obtain⟨a,_,_,ha,_⟩:=(iJ (O t ht).1).2;exact⟨a,iK ⟨gj _,ha⟩⟩
   let o:=s1.min' aK;let s2:=s1.filter fun j=>o < j
   have ba:s2.Nonempty:=by
    obtain⟨a,b,aF,ha,hb⟩:=(iJ (O t ht).1).2
    exact⟨b,iK ⟨iK ⟨gj _,hb⟩,gC (min'_le s1 a (iK ⟨gj _,ha⟩)) aF⟩⟩
   let L:=s2.min' ba;have bh:bd.min' (a5▸aK)=o:=by simp[a5,o]
   have c7:(bd.filter fun j=>bd.min' (a5▸aK) < j).min' (by simpa[a5,bh] using ba)=L:=by
    have cp:(bd.filter fun j=>bd.min' (a5▸aK) < j)=s2:=(by simp only[a5];rfl);simp[cp,L]
   let a0:ℕ:=(v.1+v.2-(A o).1-(A o).2).toNat;let a4:ℕ:=(v.1+v.2-(A L).1-(A L).2).toNat
   have aN:a0≤(t.2 o).1.length :=(ah (A o) (t.2 o).1 v (iJ (min'_mem s1 aK)).2).1
   have aZ:a4≤(t.2 L).1.length :=(ah (A L) (t.2 L).1 v (iJ (iJ (min'_mem s2 ba)).1).2).1
   have aX:=al t ht v o L rfl (fun _ =>rfl) (fun _ =>rfl)
   have bL:=al (inv t ht) bK v o L cO (fun _ =>by simp[bd,a5,o]) (fun _ =>by
     have cq:(bd.filter fun j=>o < j)=s2:=by rw[a5]
     simp[bd,cq,L])
   have aS:(inv (inv t ht) bK).1=t.1:=by rw[bL.1,aX.1,eF,Equiv.swap_mul_self,eo]
   refine Sigma.ext aS ?_
   have cn:∀(bn bl:Equiv.Perm (Fin l)) (h:bn=bl)
    (bE:∀i,lZ (A i) (B (bn i))) (bD:∀i,lZ (A i) (B (bl i))),(∀j,(bE j).1=(bD j).1)->HEq bE bD:=by
    rintro _ _ rfl bE bD h;exact heq_of_eq (funext fun j=>gX (h j))
   refine cn _ _ aS (inv (inv t ht) bK).2 t.2 fun j=> ?_
   have aR:L≠o:=bW.symm;rw[bL.2 j];by_cases h1:j=o
   · rw[if_pos h1,h1,aX.2 o,if_pos rfl,aX.2 L,if_neg aR,if_pos rfl,
      List.take_append_of_le_length (by rw[List.length_take];exact Nat.le_min.mpr ⟨ip _,aN⟩),
      bZ,Nat.min_self,
      List.drop_append_of_le_length (by rw[List.length_take];exact Nat.le_min.mpr ⟨ip _,aZ⟩),
      List.drop_eq_nil_of_le (List.length_take_le _ _),b7,b3]
   · rw[if_neg h1];by_cases h2:j=L
     · rw[if_pos h2,h2,aX.2 L,if_neg aR,if_pos rfl,aX.2 o,if_pos rfl,
        List.take_append_of_le_length (by rw[List.length_take];exact Nat.le_min.mpr ⟨ip _,aZ⟩),
        bZ,Nat.min_self,
        List.drop_append_of_le_length (by rw[List.length_take];exact Nat.le_min.mpr ⟨ip _,aN⟩),
        List.drop_eq_nil_of_le (List.length_take_le _ _),b7,b3]
     · rw[if_neg h2,aX.2 j,if_neg h1,if_neg h2]
private lemma ml {l : ℕ} (A B : Fin l → lk) (bC : ∀ i₁ i₂ o L : Fin l, i₁ < i₂ → o < L →
  ∀ (ai : lZ (A o) (B i₂)) (aj : lZ (A L) (B i₁)), ¬ mc (A o) (A L) ai.1 aj.1) :
 (Nat.card { w:∀j:Fin l,lZ (A j) (B j) // ∀o L:Fin l,o < L->mc (A o) (A L) (w o).1 (w L).1 } : ℤ) =
  Matrix.det fun i j:Fin l=>(Nat.card (lZ (A j) (B i)):ℤ):=by
 classical
 let _:∀i j:Fin l,Finite (lZ (A j) (B i)):=fun i j=>mb (A j) (B i)
 let _:∀i j:Fin l,Fintype (lZ (A j) (B i)):=fun i j=>kR _;let _:Fintype (md A B):=Sigma.instFintype
 have bi:(Matrix.det fun i j:Fin l=>(Nat.card (lZ (A j) (B i)):ℤ)) =∑t:md A B,(i9 t.1:ℤ):=by
  change (of fun i j:Fin l=>(Nat.card (lZ (A j) (B i)):ℤ)).det= _;rw[Matrix.det_apply]
  refine Eq.symm ((Fintype.sum_sigma (f:=fun t:md A B =>(i9 t.1:ℤ))).trans ?_)
  simp only[of_apply,sum_const,card_univ,Fintype.card_pi,nsmul_eq_mul,Nat.cast_prod,fE]
  exact gF rfl fun σ _ =>by simp only[Units.smul_def,zsmul_eq_mul];exact mul_comm _ _
 rw[bi];let aD:Finset (md A B):=univ.filter (me A B);let be:Finset (md A B):=univ.filter (fun
  t=>¬me A B t)
 have bx:(∑t:md A B,(i9 t.1:ℤ)) =(∑t∈aD,(i9 t.1:ℤ))+(∑t∈be,(i9 t.1:ℤ)):=by rw[<-k6 univ (me A B)]
 rw[bx]
 have cr:(∑t∈be,(i9 t.1:ℤ))=0:=mh1_ml1 A B
 rw[cr,eu]
 have ak:∀t∈aD,t.1=1:=by
  intro t ht;have cf:me A B t:=(iJ ht).2
  have bX:gg t.1:=by
   intro o L aY;by_contra ce;rcases eq_or_lt_of_le (le_of_not_gt ce) with bF|co
   · exact jf (t.1.injective bF) (ne_of_gt aY)
   · exact bC (t.1 L) (t.1 o) o L co aY (t.2 o) (t.2 L) (cf o L aY)
  have cd:Set.range (t.1:Fin l->Fin l)=Set.range id:=by ext i;simp
  exact Equiv.ext (ir (mi bX strictMono_id cd))
 have b5:(∑t∈aD,(i9 t.1:ℤ))=(aD.card:ℤ):=by
  trans ∑ _t ∈ aD, (1:ℤ)
  · exact Finset.sum_congr rfl fun t ht=>by simp[ak t ht]
  · simp
 rw[b5];congr 1;have cS:aD.card=Nat.card aD:=(by rw[fE,Fintype.card_coe]);rw[cS]
 refine jJ
  {toFun:=fun w=>⟨⟨1,w.1⟩,iK ⟨gj _,w.2⟩⟩
   invFun:=fun t =>
    let c0:∀(σ:Equiv.Perm (Fin l)),σ=1 ->(∀j,lZ (A j) (B (σ j)))->∀j,lZ (A j) (B j):=by
     rintro _ rfl f;exact f
    ⟨c0 t.1.1 (ak t.1 t.2) t.1.2,fun o L aY=>by
     rcases t with ⟨⟨σ,f⟩,ht⟩;have cl:σ=1:=ak ⟨σ,f⟩ ht;subst cl
     exact(iJ ht).2 o L aY⟩
   left_inv:=fun w=>gX rfl
   right_inv:=fun t=>by
    apply gX
    rcases t with ⟨⟨σ,f⟩,ht⟩;have cl:σ=1:=ak ⟨σ,f⟩ ht
    subst cl;rfl }
private def mm (lo h : ℤ) : ∀{k:ℕ},(Fin k->ℤ)->lp
 | 0,_ =>List.replicate (h-lo).toNat true
 | _ + 1,y =>List.replicate (y 0-lo).toNat true ++ [false] ++mm (y 0) h (fun i=>y i.succ)
private lemma mn (h lo L : ℤ) :
 ∀{k:ℕ} (y:Fin k->ℤ),Monotone y->(∀i:Fin k,lo≤y i/\y i≤L)->lo≤L ->lY (h,lo) (h+(k:ℤ),L) (mm lo L y)
 | 0,_,_,_,hle=>by
  refine⟨?_,?_⟩
  · simp[mm,List.count_replicate]
  · simp only[mm,List.count_replicate,beq_self_eq_true,↓reduceIte];omega
 | k+1,y,hmono,hbd,_ =>by
  have Z:=hbd 0
  have o:=mn (h+1) (y 0) L (fun i=>y i.succ) (fun a b O=>hmono (Fin.succ_le_succ_iff.mpr O))
   (fun i=>⟨hmono (Fin.zero_le i.succ),(hbd i.succ).2⟩) Z.2
  simp only[mm,lY,List.count_append,List.count_replicate,List.count_cons,List.count_nil] at o ⊢
  exact⟨by have:=o.1;simp at this ⊢;omega,by have h2:=o.2;have h1:=Z.1;simp at h2 ⊢;omega⟩
private def mo : ℤ->ℕ->lp->ℤ
 | y,_,[]=>y
 | y,0,false :: _ =>y
 | y,d+1,false :: bs=>mo y d bs
 | y,d,true :: bs=>mo (y+1) d bs
private def mq (lo : ℤ) (w : lp) (d : ℕ) : ℤ :=mo lo d w
private lemma mr (lo O : ℤ) :
 ∀{k:ℕ} (y:Fin k->ℤ),Monotone y->(∀i:Fin k,lo≤y i/\y i≤O) ->∀i:Fin k,mq lo (mm lo O y) i.1=y i
 | 0,_,_,_,i=>il i
 | _ + 1,y,hmono,hbd,i=>by
  have L:∀(n:ℕ) (o:ℤ) (d:ℕ) (h:lp),mo o d (List.replicate n true ++ h) =mo (o+(n:ℤ)) d h:=by
   intro n
   induction n with
   | zero=>intro o d h;simp
   | succ n ih =>intro o d h;simp only[List.replicate_succ,List.cons_append,mo,ih];congr 1;omega
  simp only[mq,mm,List.append_assoc,L];have h0:lo+((y 0-lo).toNat:ℤ)=y 0:=by have:=(hbd 0).1;omega
  rw[h0];refine Fin.cases ?_ ?_ i
  · simp[mo]
  · intro j;simp only[Fin.val_succ,List.singleton_append,mo]
    exact mr (y 0) O (fun r=>y r.succ) (fun a b Z=>hmono (Fin.succ_le_succ_iff.mpr Z))
     (fun r=>⟨hmono (Fin.zero_le r.succ),(hbd r.succ).2⟩) j
private lemma ms (o lo Z : ℤ) :
 ∀(w:lp) (k:ℕ),lY (o,lo) (o+(k:ℤ),Z) w ->(Monotone fun i:Fin k=>mq lo w i.1) /\
  (∀i:Fin k,lo≤mq lo w i.1 /\mq lo w i.1≤Z) /\mm lo Z (fun i:Fin k=>mq lo w i.1)=w
 | [],k,hw=>by
  simp only[lY,List.count_nil,dW,add_zero] at hw;have a8:k=0:=(by omega);subst a8
  have ah:Z=lo:=(by omega);subst ah;exact⟨fun i=>il i,fun i=>il i,by simp[mm]⟩
 | true :: bs,k,hw=>by
  have a4:lY (o,lo+1) (o+(k:ℤ),Z) bs:=by
   simp only[lY,List.count_cons] at hw ⊢
   exact⟨by have:=hw.1;simp at this;omega,by have:=hw.2;simp at this;omega⟩
  obtain⟨hm,L,O⟩:=ms o (lo+1) Z bs k a4;have ai:∀d,mq lo (true :: bs) d=mq (lo+1) bs d:=fun _ =>rfl
  simp only[ai];refine⟨hm,fun i=>⟨by have:=(L i).1;omega,(L i).2⟩,?_⟩
  cases k with
  | zero =>
   simp only[mm] at O ⊢;have a7:lo+1≤Z:=by have:=a4.2;simp at this;omega
   have a0:(Z-lo).toNat=(Z-(lo+1)).toNat+1:=(by omega);rw[a0,List.replicate_succ,O]
  | succ k =>
   simp only[mm,List.append_assoc] at O ⊢;have a7:lo+1≤mq (lo+1) bs 0:=(L 0).1
   have a0:(mq (lo+1) bs (0:Fin (k+1)).1-lo).toNat =
    (mq (lo+1) bs (0:Fin (k+1)).1-(lo+1)).toNat+1:=by
    simp only[Fin.val_zero];omega
   rw[a0,List.replicate_succ,List.cons_append,O]
 | false :: bs,k,hw=>by
  have a5:0 < k:=by simp only[lY,List.count_cons] at hw;have:=hw.1;simp at this;omega
  obtain⟨k',rfl⟩:∃k',k=k'+1:=⟨k-1,by omega⟩
  have a4:lY (o+1,lo) (o+1+(k':ℤ),Z) bs:=by
   simp only[lY,List.count_cons] at hw ⊢
   exact⟨by have:=hw.1;simp at this;omega,by have:=hw.2;simp at this;omega⟩
  obtain⟨hm,L,O⟩:=ms (o+1) lo Z bs k' a4;have a3:lo≤Z:=(by have:=a4.2;omega);refine⟨?_,?_,?_⟩
  · intro a b aj
    refine Fin.cases ?_ (fun a'=>Fin.cases (fun h=>jf h (by simp))
     (fun b' h=>hm (Fin.succ_le_succ_iff.mp h)) b) a aj
    refine Fin.cases (fun _ =>ip _) (fun b' _ =>(L b').1) b
  · intro i;refine Fin.cases ⟨ip _,a3⟩ (fun j=>L j) i
  · have h0:mq lo (false :: bs) 0=lo:=rfl
    have a6:(fun i:Fin k'=>mq lo (false :: bs) i.succ.1) =(fun i:Fin k'=>mq lo bs i.1):=rfl
    simp only[mm,Fin.val_zero,h0,sub_self,Int.toNat_zero,List.replicate_zero,
     b7,List.singleton_append,a6,O]
private lemma mv (a4 lo hi : ℤ) :
 ∀{k:ℕ} (y:Fin k->ℤ),Monotone y->(∀i:Fin k,lo≤y i/\y i≤hi)->lo≤hi ->
  ∀v:lk,v∈l7 (a4,lo) (mm lo hi y) ↔∃d:ℕ,∃_:d≤k,v.1=a4+(d:ℤ) /\
    (if hd:d=0 then lo else y ⟨d-1,by omega⟩)≤v.2 /\v.2≤(if hd:d < k then y ⟨d,hd⟩ else hi)
 | 0,_,_,_,hle,v=>by
  have a5:∀(n:ℕ) (x a0:ℤ) (u:lk),u∈l7 (x,a0) (List.replicate n true) ↔
    u.1=x/\a0≤u.2 /\u.2≤a0+(n:ℤ):=by
   intro n
   induction n with
   | zero =>
    intro x a0 u;simp only[List.replicate_zero,l7,List.mem_singleton,dW,add_zero]
    exact⟨fun h=>⟨gH Prod.fst h,by rw[h],by rw[h]⟩,fun⟨Z,L,O⟩=>gY Z (by omega)⟩
   | succ n ih =>
    intro x a0 u;simp only[List.replicate_succ,l7,l0,↓reduceIte,List.mem_cons,ih];constructor
    · rintro(rfl|⟨Z,L,O⟩)<;>omega
    · rintro⟨Z,L,O⟩;rcases eq_or_lt_of_le L with ai|ak
      · exact gh (gY Z ai.symm)
      · exact gi ⟨Z,by omega,by omega⟩
  simp only[mm,a5,Nat.le_zero];constructor
  · rintro⟨Z,L,O⟩;exact⟨0,rfl,by omega,by simp[L],by simp;omega⟩
  · rintro⟨d,rfl,Z,L,O⟩;exact⟨by omega,by simpa using L,by simp at O;omega⟩
 | k+1,y,hmono,hbd,_,v=>by
  have a7:∀(pt:lk) (n:ℕ) (a3:lp) (u:lk),u∈l7 pt (List.replicate n true ++ false :: a3) ↔
    (u.1=pt.1 /\pt.2≤u.2 /\u.2≤pt.2+(n:ℤ)) \/u∈l7 (pt.1+1,pt.2+(n:ℤ)) a3:=by
   intro pt n
   induction n generalizing pt with
   | zero =>
    intro a3 u
    simp only[List.replicate_zero,b7,l7,l0,Bool.false_eq_true,↓reduceIte,List.mem_cons,dW,add_zero]
    constructor
    · rintro(rfl|h)
      · exact gh ⟨rfl,ip _,ip _⟩
      · exact gi h
    · rintro(⟨Z,L,O⟩|h)
      · exact gh (gY Z (by omega))
      · exact gi h
   | succ n ih =>
    intro a3 u;simp only[List.replicate_succ,List.cons_append,l7,l0,↓reduceIte,List.mem_cons,ih]
    constructor
    · rintro(rfl|⟨Z,L,O⟩|h)
      · exact gh ⟨rfl,ip _,by omega⟩
      · exact gh ⟨Z,by omega,by omega⟩
      · exact gi (by
         have ah:(pt.1+1,pt.2+1+(n:ℤ)) =(pt.1+1,pt.2+((n+1:ℕ):ℤ)):=gY rfl (by omega)
         rwa[<-ah])
    · rintro(⟨Z,L,O⟩|h)
      · rcases eq_or_lt_of_le L with ai|ak
        · exact gh (gY Z ai.symm)
        · exact gi (gh ⟨Z,by omega,by omega⟩)
      · exact gi (gi (by
         have ah:(pt.1+1,pt.2+1+(n:ℤ)) =(pt.1+1,pt.2+((n+1:ℕ):ℤ)):=gY rfl (by omega)
         rwa[ah]))
  simp only[mm,List.append_assoc,List.singleton_append,a7];have h0:=hbd 0
  have aj:lo+((y 0-lo).toNat:ℤ)=y 0:=(by omega);rw[aj]
  have al:=mv (a4+1) (y 0) hi (fun i=>y i.succ) (fun a b am=>hmono (Fin.succ_le_succ_iff.mpr am))
   (fun i=>⟨hmono (Fin.zero_le i.succ),(hbd i.succ).2⟩) h0.2 v
  rw[al];constructor
  · rintro(⟨Z,L,O⟩|⟨d,hd,Z,L,O⟩)
    · exact⟨0,iw _,by omega,by simp[L],by simp[O]⟩
    · refine⟨d+1,Nat.succ_le_succ hd,by omega,?_,?_⟩
      · simp only[Nat.add_one_ne_zero,↓reduceDIte,bm];by_cases a8:d=0
        · subst a8;simpa using L
        · simp only[a8,↓reduceDIte] at L;convert L using 2;ext;simp;omega
      · by_cases a6:d < k
        · have o:d+1 < k+1:=Nat.succ_lt_succ a6;simp only[a6,↓reduceDIte] at O;simpa[o] using O
        · have o:¬(d+1 < k+1):=(by omega);simp only[a6,↓reduceDIte] at O;simpa[o] using O
  · rintro⟨d,hd,Z,L,O⟩
    cases d with
    | zero =>simp only[↓reduceDIte,Nat.zero_lt_succ] at L O;exact gh ⟨by omega,L,O⟩
    | succ d =>
     refine gi ⟨d,Nat.le_of_succ_le_succ hd,by omega,?_,?_⟩
     · simp only[Nat.add_one_ne_zero,↓reduceDIte,bm] at L;by_cases a8:d=0
       · subst a8;simpa using L
       · simp only[a8,↓reduceDIte];convert L using 2;ext;simp;omega
     · by_cases a6:d < k
       · have o:d+1 < k+1:=Nat.succ_lt_succ a6;simp only[o,↓reduceDIte] at O;simpa[a6] using O
       · have o:¬(d+1 < k+1):=(by omega);simp only[o,↓reduceDIte] at O;simpa[a6] using O
private lemma mh1_mw1 {l : ℕ} (Z mu : Fin l → ℕ) (m : ℕ) (aA : Antitone Z) (aS : Antitone mu)
 (A : Fin l → lk) (hA : A = fun j : Fin l => ((mu j : ℤ) - (j : ℤ), (j : ℤ))) :
 ∀(y:∀i:Fin l,Fin (Z i-mu i)->ℤ) (_:∀i,Monotone (y i))
 (_:∀i (d:Fin (Z i-mu i)),(i:ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ)),(∀o L:Fin l,o < L ->mc (A o) (A L)
   (mm (o:ℤ) ((m:ℤ)+(o:ℤ)) (y o))
   (mm (L:ℤ) ((m:ℤ)+(L:ℤ)) (y L))) ↔
 (∀(o L:Fin l) (j:ℕ),o < L ->(ah:mu o≤j)->(aK:j < Z o)->(aj:mu L≤j)->(aJ:j < Z L) ->
  y o ⟨j-mu o,gp ah (by omega)⟩ < y L ⟨j-mu L,gp aj (by omega)⟩):=by
 subst hA;intro y ak al;constructor
 · intro aD o L j hi aO br aN b5
   have an:∀(r:ℕ) (hr:r+1 < l),let a0:Fin l:=⟨r,g9 hr⟩
    let O:Fin l:=⟨r+1,hr⟩
    (ah:mu a0≤j)->(aK:j < Z a0)->(aj:mu O≤j)->(aJ:j < Z O) ->y a0 ⟨j-mu a0,gp ah (by omega)⟩ <
     y O ⟨j-mu O,gp aj (by omega)⟩:=by
    intro r hr a0 O ah aK aj aJ;by_contra c0
    have aU:∀(a4 a3:ℕ) (aF:a4 < Z a0-mu a0) (am:a3 < Z O-mu O),
     mu a0+a4=mu O+a3->y O ⟨a3,am⟩≤y a0 ⟨a4,aF⟩->False:=by
     intro a4
     induction a4 with
     | zero =>
      intro a3 aF am bv bu;let v:lk:=((mu a0:ℤ)-(r:ℤ),y O ⟨a3,am⟩);have bH:=(al O ⟨a3,am⟩).1
      have aw:=(al O ⟨a3,am⟩).2;simp only[O] at bH aw;apply aD a0 O (jc (hC r)) v
      · rw[mv _ _ _ (y a0) (ak a0) (al a0) (by omega)]
        exact⟨0,iw _,by change (mu a0:ℤ)-(r:ℤ)=(mu a0:ℤ)-(r:ℤ)+0;omega,
         by simp only[↓reduceDIte,v];change (r:ℤ)≤y O ⟨a3,am⟩;change ((r+1:ℕ):ℤ)≤y O ⟨a3,am⟩ at bH;
            omega,
         by simp only[aF,↓reduceDIte,v];exact bu⟩
      · rw[mv _ _ _ (y O) (ak O) (al O) (by omega)];have aM:mu O≤mu a0:=aS (jd (Nat.le_succ r))
        refine⟨a3+1,by omega,by change (mu a0:ℤ)-(r:ℤ)=(mu O:ℤ) - ↑(r+1) + ↑(a3+1);omega,
         by simp[v],?_⟩
        by_cases ao:a3+1 < Z O-mu O
        · simp only[ao,↓reduceDIte,v];exact ak O (jd (Nat.le_succ a3))
        · simp only[ao,↓reduceDIte,v];exact aw
     | succ a4 ih =>
      intro a3 aF am bv bu;have aM:mu O≤mu a0:=aS (jd (Nat.le_succ r));have ap:0 < a3:=by omega
      by_cases aT:y O ⟨a3,am⟩ < y a0 ⟨a4,g9 aF⟩
      · exact ih (a3-1) (g9 aF) (by omega) (by omega) (gA (ak O (jd (by omega))) (iq aT))
      · let v:lk:=((mu a0:ℤ)+(a4:ℤ)+1-(r:ℤ),y O ⟨a3,am⟩);have aw:=(al O ⟨a3,am⟩).2
        apply aD a0 O (jc (hC r)) v
        · rw[mv _ _ _ (y a0) (ak a0) (al a0) (by omega)]
          refine⟨a4+1,by omega,by change (mu a0:ℤ)+(a4:ℤ)+1-(r:ℤ) =(mu a0:ℤ)-(r:ℤ) + ↑(a4+1);omega,
           by simp only[Nat.add_one_ne_zero,↓reduceDIte,bm,v];omega,
           by simp only[aF,↓reduceDIte,v];exact bu⟩
        · rw[mv _ _ _ (y O) (ak O) (al O) (by omega)]
          refine⟨a3+1,by omega,by change (mu a0:ℤ)+(a4:ℤ)+1-(r:ℤ) =
            (mu O:ℤ) - ↑(r+1) + ↑(a3+1);omega,
           by simp[v],?_⟩
          by_cases ao:a3+1 < Z O-mu O
          · simp only[ao,↓reduceDIte,v];exact ak O (jd (Nat.le_succ a3))
          · simp only[ao,↓reduceDIte,v];exact aw
    exact aU (j-mu a0) (j-mu O) _ _ (by omega) (by omega)
   have aR:∀(s:ℕ) (hs:o.1+(s+1) < l) (aY:mu ⟨o.1+(s+1),hs⟩≤j) (aW:j < Z ⟨o.1+(s+1),hs⟩),
    y o ⟨j-mu o,gp aO (by omega)⟩ < y ⟨o.1+(s+1),hs⟩
      ⟨j-mu ⟨o.1+(s+1),hs⟩,gp aY (by omega)⟩:=by
    intro s
    induction s with
    | zero=>intro hs aY aW;exact an o.1 hs aO br aY aW
    | succ s ih =>
     intro hs aY aW;have bi:o.1+(s+1) < l:=by omega
     have aX:mu ⟨o.1+(s+1),bi⟩≤j :=gA (aS (jd (by omega))) aO
     have aV:j < Z ⟨o.1+(s+1),bi⟩ :=gB aW (aA (jd (by omega)))
     exact lt_trans (ih bi aX aV) (an (o.1+(s+1)) hs aX aV aY aW)
   have bt:o.1 < L.1:=hi;let t:ℕ:=L.1-o.1-1;have ht:o.1+(t+1)=L.1:=by omega
   have hs:o.1+(t+1) < l:=ht▸L.2;have ai:(⟨o.1+(t+1),hs⟩:Fin l)=L:=gI ht
   have bj:=aR t hs (by rwa[ai]) (by rwa[ai])
   have hc:∀(k:Fin l) (hk:k=L) (bf:j-mu k < Z k-mu k)
    (be:j-mu L < Z L-mu L),y k ⟨j-mu k,bf⟩=y L ⟨j-mu L,be⟩:=by
    rintro _ rfl _ _;rfl
   rwa[hc ⟨o.1+(t+1),hs⟩ ai _ _] at bj
 · intro aB o L hi v bG bF;rw[mv _ _ _ (y o) (ak o) (al o) (by omega)] at bG
   rw[mv _ _ _ (y L) (ak L) (al L) (by omega)] at bF;obtain⟨a4,aF,bX,hl1,bY⟩:=bG
   obtain⟨a3,am,bW,c9,hu2⟩:=bF
   have bU:(mu o:ℤ)-(o:ℤ)+(a4:ℤ)=(mu L:ℤ)-(L:ℤ)+(a3:ℤ) :=bX.symm.trans bW;have bt:o.1 < L.1:=hi
   have bJ:mu L≤mu o:=aS (iq hi);have bp:Z L≤Z o:=aA (iq hi);have ap:0 < a3:=by omega
   by_cases aZ:a4 < Z o-mu o
   · simp only[aZ,↓reduceDIte] at bY;simp only[iG ap,↓reduceDIte] at c9;let j:=mu o+a4
     have aN:mu L≤j:=(by omega);have b5:j < Z L:=by omega
     have b4:=aB o L j hi (by omega) (by omega) aN b5
     have bK:y L ⟨j-mu L,gp aN (by omega)⟩ ≤y L ⟨a3-1,by omega⟩ :=ak L (jd (by omega))
     have b9:(⟨j-mu o,gp (by omega) (by omega)⟩ :
      Fin (Z o-mu o))=⟨a4,aZ⟩:=gI (Nat.add_sub_cancel_left (mu o) a4)
     rw[b9] at b4;omega
   · omega
private lemma mw {l : ℕ} (Z mu : Fin l → ℕ) (m : ℕ)
 (aA : Antitone Z) (aS : Antitone mu) (bo : ∀ i : Fin l, mu i ≤ Z i) :
 (Nat.card (lX Z mu m):ℤ) =Matrix.det fun i j:Fin l =>
   if (i:ℤ)-(j:ℤ)+(m:ℤ)<0\/(Z i:ℤ)-(mu j:ℤ)<(i:ℤ)-(j:ℤ)
   then 0
   else ((Z i+m-mu j).choose ((i:ℤ)-(j:ℤ)+(m:ℤ)).toNat:ℤ):=by
 let A:Fin l->lk:=fun j=>((mu j:ℤ)-(j:ℤ),(j:ℤ));let B:Fin l->lk:=fun i=>((Z i:ℤ)-(i:ℤ),(m:ℤ)+(i:ℤ))
 have aP:∀o L a6 a5:Fin l,o < L->a6 < a5 ->∀(av:lZ (A a6) (B L)) (ar:lZ (A a5) (B o)),
   ¬mc (A a6) (A a5) av.1 ar.1:=by
  intro o L a6 a5 hi hj av ar;apply mh (A a6) (A a5) (B L) (B o) av.1 ar.1 av.2 ar.2
  · have:=aS (iq hj);simp[A];omega
  · simp[A];omega
  · have:=aA (iq hi);simp[B];omega
  · simp[B];omega
 have bn:=ml A B aP;have bk:(fun i j:Fin l=>(Nat.card (lZ (A j) (B i)):ℤ)) =fun i j:Fin l =>
   if (i:ℤ)-(j:ℤ)+(m:ℤ)<0\/(Z i:ℤ)-(mu j:ℤ)<(i:ℤ)-(j:ℤ)
   then 0
   else ((Z i+m-mu j).choose ((i:ℤ)-(j:ℤ)+(m:ℤ)).toNat:ℤ):=by
  funext i j;rw[ma];simp only[A,B]
  by_cases aI :
   (i:ℤ)-(j:ℤ)+(m:ℤ)<0\/(Z i:ℤ)-(mu j:ℤ)<(i:ℤ)-(j:ℤ)
  · rw[if_pos aI,if_neg (by omega)]
  · rw[if_neg aI,if_pos (by omega)];congr 2<;>omega
 rw[<-bk,<-bn];congr 1;let bd:= { w:∀j:Fin l,lZ (A j) (B j) //
            ∀a6 a5:Fin l,a6 < a5->mc (A a6) (A a5) (w a6).1 (w a5).1 }
 have a8:=mh1_mw1 Z mu m aA aS A rfl
 refine jJ
  {toFun:=fun x =>
   let y:∀i:Fin l,Fin (Z i-mu i)->ℤ :=fun i d=>((m-x.1 i.1 (mu i+d.1):ℕ):ℤ)+(i:ℤ)
   have ak:∀i,Monotone (y i):=fun i a b bC=>by
    have bB:a.1≤b.1:=bC;have ca:=a.2;have bA:=b.2
    have hr:=x.2.2.2.1 i (mu i+a.1) (mu i+b.1) (by omega) (by omega) (by omega)
    have bc:=x.2.2.1 i.1 (mu i+a.1) ⟨i.2,by simp only[Fin.eta];omega,by simp only[Fin.eta];omega⟩
    have bb:=x.2.2.1 i.1 (mu i+b.1) ⟨i.2,by simp only[Fin.eta];omega,by simp only[Fin.eta];omega⟩
    dsimp only[y];omega
   have al:∀(i:Fin l) (d:Fin (Z i-mu i)),(i:ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ):=fun i d=>by
    dsimp only[y];omega
   ⟨fun i=>⟨mm (i:ℤ) ((m:ℤ)+(i:ℤ)) (y i),by
    have hp:=mn ((mu i:ℤ)-(i:ℤ)) (i:ℤ) ((m:ℤ)+(i:ℤ)) (y i) (ak i) (al i) (by omega);have bL:=bo i
    have aq:((mu i:ℤ)-(i:ℤ)+((Z i-mu i:ℕ):ℤ),(m:ℤ)+(i:ℤ)) =B i:=gY (by dsimp[B];omega) rfl
    rwa[aq] at hp⟩,
    (a8 y ak al).mpr fun o L j hi ah aK aj aJ=>by
     have hc:=x.2.2.2.2 o L j (iq hi) ah aK aj aJ;have bc:=x.2.2.1 o.1 j ⟨o.2,ah,aK⟩
     have bb:=x.2.2.1 L.1 j ⟨L.2,aj,aJ⟩;have bE:mu o+(j-mu o)=j:=by omega
     have bD:mu L+(j-mu L)=j:=(by omega);have bl:(o:ℤ)<(L:ℤ):=by exact_mod_cast hi
     dsimp only[y];rw[bE,bD];omega⟩
   invFun:=fun w =>
    let y:∀i:Fin l,Fin (Z i-mu i)->ℤ :=fun i d=>mq (i:ℤ) (w.1 i).1 d.1
    have a7:∀i,Monotone (y i) /\(∀d,(i:ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ)) /\
     mm (i:ℤ) ((m:ℤ)+(i:ℤ)) (y i)=(w.1 i).1:=fun i=>by
     refine ms ((mu i:ℤ)-(i:ℤ)) (i:ℤ) ((m:ℤ)+(i:ℤ)) (w.1 i).1 (Z i-mu i) ?_
     have bL:=bo i
     have aq:((mu i:ℤ)-(i:ℤ)+((Z i-mu i:ℕ):ℤ),(m:ℤ)+(i:ℤ)) =B i:=gY (by dsimp[B];omega) rfl
     rw[aq];exact(w.1 i).2
    have aB :=(a8 y (fun i=>(a7 i).1) (fun i=>(a7 i).2.1)).mp fun o L hi=>by
      rw[(a7 o).2.2,(a7 L).2.2];exact w.2 o L hi
    ⟨fun i j =>if hi:i < l then
      if hj:mu ⟨i,hi⟩≤j/\j < Z ⟨i,hi⟩ then
       m-(y ⟨i,hi⟩ ⟨j-mu ⟨i,hi⟩,gp hj.1 (by omega)⟩-(i:ℤ)).toNat
      else 0
     else 0,
     ⟨fun i j c7=>by
      by_cases hi:i < l
      · have c3:¬(mu ⟨i,hi⟩≤j/\j < Z ⟨i,hi⟩):=fun hj=>c7 ⟨hi,hj⟩;simp[hi,c3]
      · simp[hi],
      fun i j ⟨hi,hj⟩=>by simp[hi,hj],fun i a6 a5 h1 bN h2=>by
       have b8:mu i≤a6/\a6 < Z i:=⟨h1,gC bN h2⟩;have b6:mu i≤a5/\a5 < Z i:=⟨gA h1 bN,h2⟩
       have hm:=(a7 i).1 (show (⟨a6-mu i,gp b8.1 (by omega)⟩:Fin (Z i-mu i)) ≤
        ⟨a5-mu i,gp b6.1 (by omega)⟩ from
        jd (by omega))
       have bc:=(a7 i).2.1 ⟨a6-mu i,gp b8.1 (by omega)⟩
       have bb:=(a7 i).2.1 ⟨a5-mu i,gp b6.1 (by omega)⟩;dsimp only
       rw[dif_pos i.2,dif_pos b6,dif_pos i.2,dif_pos b8];simp only[Fin.eta]
       exact Nat.sub_le_sub_left (by omega) m,
      fun o L j hi ah aK aj aJ=>by
       rcases eq_or_lt_of_le hi with rfl|b4
       · rfl
       · have hc:=aB o L j b4 ah aK aj aJ;have bc:=(a7 o).2.1 ⟨j-mu o,gp ah (by omega)⟩
         have bb:=(a7 L).2.1 ⟨j-mu L,gp aj (by omega)⟩;have b8:mu o≤j/\j < Z o:=⟨ah,aK⟩
         have b6:mu L≤j/\j < Z L:=⟨aj,aJ⟩;dsimp only
         rw[dif_pos L.2,dif_pos b6,dif_pos o.2,dif_pos b8];have bl:(o:ℤ)<(L:ℤ):=by exact_mod_cast b4
         simp only[Fin.eta];have h1l:(o:ℤ)≤y o ⟨j-mu o,gp ah (by omega)⟩:=bc.1
         have h2l:(L:ℤ)≤y L ⟨j-mu L,gp aj (by omega)⟩:=bb.1
         have hc':y o ⟨j-mu o,gp ah (by omega)⟩ < y L ⟨j-mu L,gp aj (by omega)⟩:=hc
         have aL:y o ⟨j-mu o,gp ah (by omega)⟩-(o:ℤ) ≤y L ⟨j-mu L,gp aj (by omega)⟩-(L:ℤ):=by
          have bg:∀(d:ℕ) (hd:o.1+d < l) (ga:mu ⟨o.1+d,hd⟩≤j) (gb:j < Z ⟨o.1+d,hd⟩),
           y o ⟨j-mu o,gp ah (by omega)⟩-(o:ℤ) ≤y ⟨o.1+d,hd⟩ ⟨j-mu ⟨o.1+d,hd⟩,
             gp ga (by omega)⟩-((o.1+d:ℕ):ℤ):=by
           intro d;induction d with
           | zero =>
            intro hd ga gb
            have bz:∀(k:Fin l) (hk:k=o) (p:j-mu k < Z k-mu k),y k ⟨j-mu k,p⟩-(k:ℤ) =
              y o ⟨j-mu o,gp ah (by omega)⟩-(o:ℤ):=by
             rintro _ rfl _;rfl
            exact le_of_eq (bz ⟨o.1+0,hd⟩ (gI (Nat.add_zero _)) _).symm
           | succ d ihd =>
            intro hd ga gb;have ba:o.1+d < l:=g9 hd
            have bT:mu ⟨o.1+d,ba⟩≤j :=gA (aS (jd (by omega))) ah
            have bO:j < Z ⟨o.1+d,ba⟩ :=gB gb (aA (jd (by omega)));have h1:=ihd ba bT bO
            have h2:=Int.add_one_le_of_lt (aB ⟨o.1+d,ba⟩ ⟨o.1+(d+1),hd⟩ j
              (jc (by omega)) bT bO ga gb)
            push_cast at h1 ⊢;linarith
          have c8:o.1 < L.1:=b4;have bx:o.1+(L.1-o.1)=L.1:=by omega
          have bw:o.1+(L.1-o.1) < l:=(by omega);have ai:(⟨o.1+(L.1-o.1),bw⟩:Fin l)=L:=gI bx
          have hr:=bg (L.1-o.1) bw (by rwa[ai]) (by rwa[ai])
          have bz:∀(k:Fin l) (hk:k=L) (p:j-mu k < Z k-mu k),y k ⟨j-mu k,p⟩-(k:ℤ) =
            y L ⟨j-mu L,gp aj (by omega)⟩-(L:ℤ):=by
           rintro _ rfl _;rfl
          exact(bz ⟨o.1+(L.1-o.1),bw⟩ ai _)▸hr
         have hv:=Int.toNat_le_toNat aL;exact Nat.sub_le_sub_left hv m⟩⟩
   left_inv:=fun x=>by
    apply gX;funext i j
    by_cases hi:i < l
    · by_cases hj:mu ⟨i,hi⟩≤j/\j < Z ⟨i,hi⟩
      · dsimp only;rw[dif_pos hi,dif_pos hj]
        have bI:=mr (i:ℤ) ((m:ℤ)+(i:ℤ)) (fun d:Fin (Z ⟨i,hi⟩-mu ⟨i,hi⟩) =>
          ((m-x.1 i (mu ⟨i,hi⟩+d.1):ℕ):ℤ)+(i:ℤ))
         (fun a b bC=>by
          have bB:a.1≤b.1:=bC;have ca:=a.2;have bA:=b.2
          have hr:x.1 i (mu ⟨i,hi⟩+b.1)≤x.1 i (mu ⟨i,hi⟩+a.1) :=
           x.2.2.2.1 ⟨i,hi⟩ (mu ⟨i,hi⟩+a.1) (mu ⟨i,hi⟩+b.1)
            (by omega) (by omega) (by omega)
          have hba:=x.2.2.1 i (mu ⟨i,hi⟩+a.1) ⟨hi,by omega,by omega⟩
          have hbb:=x.2.2.1 i (mu ⟨i,hi⟩+b.1) ⟨hi,by omega,by omega⟩
          change ((m-x.1 i (mu ⟨i,hi⟩+a.1):ℕ):ℤ)+(i:ℤ) ≤((m-x.1 i (mu ⟨i,hi⟩+b.1):ℕ):ℤ)+(i:ℤ)
          omega)
         (fun d=>⟨by omega,by omega⟩)
         ⟨j-mu ⟨i,hi⟩,gp hj.1 (by omega)⟩
        dsimp only at bI;rw[bI];have bq:mu ⟨i,hi⟩+(j-mu ⟨i,hi⟩)=j:=(by omega);rw[bq]
        have bM:=x.2.2.1 i j ⟨hi,hj⟩;omega
      · dsimp only;rw[dif_pos hi,dif_neg hj];exact(x.2.1 i j (fun⟨_,h⟩=>hj h)).symm
    · dsimp only;rw[dif_neg hi];exact(x.2.1 i j (fun⟨h,_⟩=>hi h)).symm
   right_inv:=fun w=>by
    apply gX;funext i;apply gX
    have bL:=bo i
    have aq:((mu i:ℤ)-(i:ℤ)+((Z i-mu i:ℕ):ℤ),(m:ℤ)+(i:ℤ)) =B i:=gY (by dsimp[B];omega) rfl
    obtain⟨_,bM,bv⟩:=ms ((mu i:ℤ)-(i:ℤ)) (i:ℤ)
     ((m:ℤ)+(i:ℤ)) (w.1 i).1 (Z i-mu i) (by rw[aq];exact(w.1 i).2)
    dsimp only;rw[<-bv];congr 1;funext d;have am:=d.2
    have hc:mu i≤mu i+d.1 /\mu i+d.1 < Z i:=⟨by omega,by omega⟩;have hb:=bM d
    rw[dif_pos i.2,dif_pos hc];have bh:mu i+d.1-mu i=d.1:=Nat.add_sub_cancel_left _ _
    change ((m-(m-(mq (i:ℤ) (w.1 i).1 (mu i+d.1-mu i)-(i:ℤ)).toNat) :
     ℕ):ℤ)+(i:ℤ)=mq (i:ℤ) (w.1 i).1 d.1
    rw[bh]
    omega }
private lemma mA {l : ℕ} (h : Fin l → ℕ) (m : ℕ) (O : Antitone h) :
 (Nat.card (lX h (fun _ =>0) m):ℤ) =Matrix.det fun i j:Fin l =>
   ly ((h i:ℤ)+(m:ℤ)) ((i:ℤ)-(j:ℤ)+(m:ℤ)):=by
 rw[mw h (fun _ =>0) m O (fun _ _ _ =>ip 0) (fun _ =>iw _)];congr 1;funext i j
 by_cases L:(i:ℤ)-(j:ℤ)+(m:ℤ)<0
 · simp[L,lE]
 · set k:ℕ:=((i:ℤ)-(j:ℤ)+(m:ℤ)).toNat;have Z:(i:ℤ)-(j:ℤ)+(m:ℤ)=(k:ℤ):=by omega
   have o:(h i:ℤ)+(m:ℤ)=((h i+m:ℕ):ℤ):=(by push_cast;ring);rw[Z,o,lG]
   by_cases a0:(h i:ℤ)-((0:ℕ):ℤ)<(i:ℤ)-(j:ℤ)
   · rw[if_pos (gi a0)];symm;exact_mod_cast Nat.choose_eq_zero_of_lt (show h i+m < k by omega)
   · rw[if_neg (by omega)];simp[k]
private def mB {l : ℕ} (h : Fin l → ℕ) : Prop :=StrictAnti h/\∀i:Fin l,0 < h i
private def mC {l : ℕ} (h : Fin l → ℕ) (i j : ℕ) : Prop :=∃hi:i < l,i≤j/\j < i+h ⟨i,hi⟩
private def mD {l : ℕ} (O : Fin l → ℕ) (m : ℕ) (pi : ℕ → ℕ → ℕ) : Prop :=
 (∀i j:ℕ,¬mC O i j->pi i j=0) /\(∀i j:ℕ,mC O i j->pi i j≤m) /\(∀(i:Fin l) (L Z:ℕ),
  i.1≤L->L≤Z->Z < i.1+O i->pi i.1 Z≤pi i.1 L) /\
 (∀(h o:Fin l) (j:ℕ),h ≤ o->h.1≤j->j < h.1+O h->o.1≤j->j < o.1+O o ->pi o.1 j≤pi h.1 j)
private abbrev mE {l : ℕ} (h : Fin l → ℕ) (m : ℕ) : Type :=
 { pi:ℕ->ℕ->ℕ//mD h m pi }
private lemma mF {l : ℕ} (h : Fin l → ℕ) (m : ℕ) :
 Finite (mE h m):=by
 let B:ℕ:=l+(univ.sup h)+1;let f:mE h m->(Fin l->Fin B->Fin (m+1)) :=fun x i j=>⟨x.1 i.1 j.1,by
   by_cases o:mC h i.1 j.1
   · exact jN (x.2.2.1 i.1 j.1 o)
   · rw[x.2.1 i.1 j.1 o];exact Nat.zero_lt_succ m⟩
 refine kQ f fun x y L=>gX ?_
 funext i j;by_cases o:mC h i j
 · obtain⟨O,_,hj⟩:=o;have a0:h ⟨i,O⟩≤univ.sup h:=le_sup (f:=h) (gj (⟨i,O⟩:Fin l))
   have Z:j < B:=(by omega);exact gH Fin.val (ir (ir L ⟨i,O⟩) ⟨j,Z⟩)
 · rw[x.2.1 i j o,y.2.1 i j o]
private lemma mG {l : ℕ} (h : Fin l → ℕ) (m : ℕ) :
 0 < Nat.card (mE h m):=by
 let _:Finite (mE h m):=mF h m
 have:Nonempty (mE h m) :=⟨⟨fun _ _ =>0,fun _ _ _ =>rfl,fun _ _ _ =>iw m,
   fun _ _ _ _ _ _ =>ip 0,fun _ _ _ _ _ _ _ _ =>ip 0⟩⟩
 exact Nat.card_pos
private lemma mH {l : ℕ} (h : Fin l → ℕ) :
 Nat.card (mE h 0)=1:=by
 let _:Finite (mE h 0):=mF h 0;let z:mE h 0 :=⟨fun _ _ =>0,fun _ _ _ =>rfl,fun _ _ _ =>ip 0,
   fun _ _ _ _ _ _ =>ip 0,fun _ _ _ _ _ _ _ _ =>ip 0⟩
 have o:Unique (mE h 0) :=
  {default:=z
   uniq:=fun x=>gX <| funext fun i=>funext fun j=>by
    by_cases L:mC h i j
    · exact Nat.le_zero.mp (x.2.2.1 i j L)
    · exact x.2.1 i j L }
 exact Nat.card_unique
private lemma mI (o : Fin 1 → ℕ) (m : ℕ) :
 Nat.card (mE o m)=(o 0+m).choose m:=by
 have a8:Nat.card (mE o m)=Nat.card (lX o (fun _ =>0) m):=by
  refine jJ
   {toFun:=fun x=>⟨x.1,
    fun i j h=>x.2.1 i j fun⟨hi,_,L⟩=>h ⟨hi,iw j,by cases i with|zero=>simpa using L|succ k=>omega⟩,
    fun i j ⟨hi,_,L⟩=>x.2.2.1 i j ⟨hi,by cases i with|zero=>exact iw j|succ k=>omega,
     by cases i with|zero=>simpa using L|succ k=>omega⟩,
    fun i a3 a0 _ a7 L=>by
     have a6:i=0:=Fin.eq_zero i;subst a6;exact x.2.2.2.1 0 a3 a0 (iw _) a7 (by simpa using L),
    fun O Z _ _ _ _ _ _ =>by
     rw[Fin.eq_zero O,Fin.eq_zero Z]⟩
    invFun:=fun x=>⟨x.1,
     fun i j h=>x.2.1 i j fun⟨hi,_,L⟩=>h ⟨hi,by cases i with|zero=>exact iw j|succ k=>omega,
      by cases i with|zero=>simpa using L|succ k=>omega⟩,
     fun i j ⟨hi,_,L⟩=>x.2.2.1 i j ⟨hi,iw j,by cases i with|zero=>simpa using L|succ k=>omega⟩,
     fun i a3 a0 _ a7 L=>by
      have a6:i=0:=Fin.eq_zero i;subst a6;exact x.2.2.2.1 0 a3 a0 (iw _) a7 (by simpa using L),
     fun O Z _ _ _ _ _ _ =>by
      rw[Fin.eq_zero O,Fin.eq_zero Z]⟩
    left_inv:=fun _ =>gX rfl
    right_inv:=fun _ =>gX rfl }
 rw[a8];have hm:=mA o m (fun i j _ =>by rw[Fin.eq_zero i,Fin.eq_zero j])
 have a4:(Matrix.det fun i j:Fin 1 =>ly ((o i:ℤ)+(m:ℤ)) ((i:ℤ)-(j:ℤ)+(m:ℤ))) =
  ly ((o 0:ℤ)+(m:ℤ)) (m:ℤ):=by
  change (of fun i j:Fin 1=>ly ((o i:ℤ)+(m:ℤ)) ((i:ℤ)-(j:ℤ)+(m:ℤ))).det= _
  rw[Matrix.det_unique];simp
 rw[a4] at hm;have a5:((o 0:ℤ)+(m:ℤ))=((o 0+m:ℕ):ℤ):=(by push_cast;ring);rw[a5,lG] at hm
 exact_mod_cast hm
private def mJ {R : Type*} [CommRing R] :
 ∀{n:ℕ},Matrix (Fin (2*n)) (Fin (2*n)) R->R
 | 0,_ =>1
 | _ + 1,A =>∑j:Fin _,(-1:R)^j.1*A 0 j.succ *mJ (A.submatrix (fY∘j.succAbove) (fY∘j.succAbove))
private def mK {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : Prop :=
 (∀i j:Fin m,A i j= -A j i)/\∀i:Fin m,A i i=0
private lemma mL {R : Type*} [CommRing R] {m k : ℕ}
 {A : Matrix (Fin m) (Fin m) R} (h : mK A) (f : Fin k → Fin m) :
 mK (A.submatrix f f) :=
 ⟨fun i j=>h.1 (f i) (f j),fun _ =>h.2 _⟩
private lemma mM {R : Type*} [CommRing R] {n : ℕ}
 {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (h : A = B) :
 mJ A=mJ B:=gH mJ h
private lemma mN {R : Type*} [CommRing R] :
 ∀{n:ℕ} (c:R) (A:Matrix (Fin (2*n)) (Fin (2*n)) R),mJ (c•A)=c^n*mJ A
 | 0,_,_ =>by simp[mJ]
 | n+1,c,A=>by
  simp only[mJ,Matrix.smul_apply,smul_eq_mul,pow_succ,fr];refine gF rfl fun j _ => ?_
  have h:(c•A).submatrix (fY∘j.succAbove) (fY∘j.succAbove) =
   c•A.submatrix (fY∘j.succAbove) (fY∘j.succAbove):=rfl
  rw[h,mN c];ring
private lemma mO {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) :
 ∀{n:ℕ} (A:Matrix (Fin (2*n)) (Fin (2*n)) R),h (mJ A)=mJ (A.map h)
 | 0,_ =>by simp[mJ]
 | n+1,A=>by
  simp only[mJ,map_sum,map_mul,map_pow,map_neg,map_one,Matrix.map_apply];refine gF rfl fun j _ => ?_
  rw[mO h];rfl
private def mP {N : ℕ} (a : Fin (N + 2)) (b : Fin (N + 1)) : Fin (N+1) :=
 if h:b.1 < a.1 then ⟨a.1-1,by omega⟩ else ⟨a.1,by have:=b.2;omega⟩
private lemma mQ {R : Type*} [CommRing R] {N : ℕ} (a : Fin (N + 2)) (b : Fin (N + 1)) :
 (a.succAbove b).succAbove (mP a b)=a /\
 (a.succAbove b).succAbove∘(mP a b).succAbove=a.succAbove∘b.succAbove /\
 mP (a.succAbove b) (mP a b)=b /\(-1:R)^(a.succAbove b).1*(-1:R)^(mP a b).1 =
  -((-1:R)^a.1*(-1:R)^b.1):=by
 have L:∀{m} (x:Fin (m+1)) (y:Fin m),(x.succAbove y).1=if y.1 < x.1 then y.1 else y.1+1:=fun x y=>by
  by_cases h:y.castSucc < x
  · rw[gN x y h,Fin.val_castSucc,if_pos (show y.1 < x.1 from h)]
  · rw[gO x y (not_lt.mp h),Fin.val_succ,if_neg (show ¬y.1 < x.1 from h)]
 have o:∀(x:Fin (N+2)) (y:Fin (N+1)),(mP x y).1=if y.1 < x.1 then x.1-1 else x.1:=fun x y=>by
  dsimp only[mP];split_ifs<;>rfl
 have h1:(a.succAbove b).succAbove (mP a b)=a:=by ext;simp only[L,o];split_ifs<;>omega
 have h2:(a.succAbove b).succAbove∘(mP a b).succAbove=a.succAbove∘b.succAbove:=by
  ext i;simp only[Function.comp_apply,L,o];split_ifs<;>omega
 have h3:mP (a.succAbove b) (mP a b)=b:=by ext;simp only[o,L];split_ifs<;>omega
 refine⟨h1,h2,h3,?_⟩
 rw[<-pow_add,<-pow_add,L];dsimp only[mP];by_cases h:b.1 < a.1
 · simp only[if_pos h,dif_pos h];rw[show a.1+b.1=(b.1+(a.1-1))+1 by omega,cg];ring
 · simp only[if_neg h,dif_neg h];rw[show b.1+1+a.1=(a.1+b.1)+1 by omega,cg];ring
private lemma mT {R : Type*} [CommRing R] {N : ℕ} (F : Fin (N + 2) → Fin (N + 1) → R)
 (hF : ∀ a b, F (a.succAbove b) (mP a b) = -F a b) :
 (∑a:Fin (N+2),∑b:Fin (N+1),F a b)=0:=by
 rw[show (∑a,∑b,F a b)=∑x:Fin (N+2)×Fin (N+1),F x.1 x.2 from
  (Fintype.sum_prod_type (fun x:Fin (N+2)×Fin (N+1)=>F x.1 x.2)).symm]
 rw[<-k6 univ (fun x:Fin (N+2)×Fin (N+1)=>x.2.1 < x.1.1) _]
 have a0:(∑x∈univ.filter (fun x:Fin (N+2)×Fin (N+1)=>x.2.1 < x.1.1),F x.1 x.2) =
  ∑y∈univ.filter (fun y:Fin (N+2)×Fin (N+1)=>¬y.2.1 < y.1.1),-F y.1 y.2:=by
  refine sum_bij (fun x _ =>(x.1.succAbove x.2,mP x.1 x.2)) ?_ ?_ ?_ ?_
  · rintro⟨a,b⟩ hx;have h:b.1 < a.1:=(iJ hx).2
    simp only[mem_filter,gj,true_and,mP,dif_pos h,gN a b (Fin.lt_def.mpr h),Fin.val_castSucc];omega
  · rintro⟨o,O⟩ _ ⟨L,Z⟩ _ he;simp only[Prod.mk.injEq] at he
    have e1:o=L:=(by rw[<-(mQ (R:=R) o O).1,he.1,he.2,(mQ (R:=R) L Z).1]);subst e1;refine gY rfl ?_
    rw[<-(mQ (R:=R) o O).2.2.1,he.1,he.2,(mQ (R:=R) o Z).2.2.1]
  · rintro⟨c,d⟩ hy;have h:¬d.1 < c.1:=(iJ hy).2
    refine⟨(c.succAbove d,mP c d),?_,gY (mQ (R:=R) c d).1 (mQ (R:=R) c d).2.2.1⟩
    simp only[mem_filter,gj,true_and,mP,dif_neg h,
     gO c d (not_lt.mp fun h'=>h (Fin.lt_def.mp h')),Fin.val_succ]
    omega
  · rintro⟨a,b⟩ _;dsimp only;rw[hF a b,neg_neg]
 rw[a0,k9,neg_add_cancel]
private lemma mW {R : Type*} [CommRing R] :
 ∀n:ℕ,(∀(A:Matrix (Fin (2*(n+1))) (Fin (2*(n+1))) R),mK A ->∀r:Fin (2*(n+1)),mJ A=(-1:R)^r.1 *
     ∑p:Fin (2*n+1),(-1:R)^p.1*A r (r.succAbove p) *
      mJ (A.submatrix (r.succAbove∘p.succAbove) (r.succAbove∘p.succAbove))) /\
  (∀(B:Matrix (Fin (2*n+1)) (Fin (2*n+1)) R),mK B ->∀q:Fin (2*n+1),(∑p:Fin (2*n+1),(-1:R)^p.1*B q p
   *
     mJ (B.submatrix p.succAbove p.succAbove))=0)
 | 0=>⟨fun A O r=>by fin_cases r<;>simp[mJ,O.1 1 0],fun B Z q=>by fin_cases q;simp[mJ,Z.2 0]⟩
 | n+1=>by
  have ih:=(mW (R:=R) n).1
  have L:∀(A:Matrix (Fin (2*(n+2))) (Fin (2*(n+2))) R),mK A ->∀r:Fin (2*(n+2)),mJ A=(-1:R)^r.1 *
     ∑p:Fin (2*(n+1)+1),(-1:R)^p.1*A r (r.succAbove p) *
      mJ (A.submatrix (r.succAbove∘p.succAbove) (r.succAbove∘p.succAbove)):=by
   intro A O r;refine Fin.cases (by simp[mJ]) (fun r0=> ?_) r
   conv_lhs=>rw[mJ,Fin.sum_univ_succAbove _ r0]
   conv_rhs=>rw[ky,eI]
   have h0:(-1:R)^r0.1*A 0 r0.succ *mJ (A.submatrix (fY∘r0.succAbove) (fY∘r0.succAbove)) =
    (-1:R)^r0.succ.1*((-1:R)^(0:Fin (2*(n+1)+1)).1 *A r0.succ (r0.succ.succAbove 0) *
     mJ (A.submatrix (r0.succ.succAbove∘(0:Fin _).succAbove)
      (r0.succ.succAbove∘(0:Fin _).succAbove))):=by
    have h:r0.succ.succAbove∘(0:Fin (2*(n+1)+1)).succAbove =
     fY∘r0.succAbove:=by ext i;simp[Fin.succ_succAbove_succ]
    rw[h,Fin.succ_succAbove_zero,Fin.val_zero,pow_zero,en,Fin.val_succ,cg,O.1 0 r0.succ];ring
   refine congr_arg₂ (· + ·) h0 ?_
   have hL:(∑a:Fin (2*(n+1)),(-1:R)^(r0.succAbove a).1 *A 0 (r0.succAbove a).succ *
    mJ (A.submatrix (fY∘(r0.succAbove a).succAbove) (fY∘(r0.succAbove a).succAbove))) =
    (-1:R)^r0.succ.1*∑a:Fin (2*(n+1)),∑b:Fin (2*n+1),
     (-1:R)^a.1*(-1:R)^b.1*A 0 (r0.succAbove a).succ *
      A r0.succ (r0.succAbove (a.succAbove b)).succ *
      mJ (A.submatrix (fY∘r0.succAbove∘a.succAbove∘b.succAbove)
       (fY∘r0.succAbove∘a.succAbove∘b.succAbove)):=by
    rw[fr];refine gF rfl fun a _ => ?_
    obtain⟨s1,s2,_,o⟩:=mQ (R:=R) r0 a;rw[ih _ (mL O _) (mP r0 a)]
    simp only[submatrix_apply,dt,Function.comp_apply,s1,fr];refine gF rfl fun b _ => ?_
    rw[show (r0.succAbove a).succAbove ((mP r0 a).succAbove b) =
     r0.succAbove (a.succAbove b) from ir s2 b,
     show (fY∘(r0.succAbove a).succAbove)∘(mP r0 a).succAbove∘b.succAbove =
      fY∘r0.succAbove∘a.succAbove∘b.succAbove from by
      funext i;exact gH fY (ir s2 (b.succAbove i))]
    have hs:(-1:R)^(r0.succAbove a).1*(-1:R)^(mP r0 a).1 =
     (-1:R)^r0.succ.1*(-1:R)^a.1:=by rw[o,Fin.val_succ,cg];ring
    linear_combination (-1:R)^b.1*A 0 (r0.succAbove a).succ *
     A r0.succ (r0.succAbove (a.succAbove b)).succ *
     mJ (A.submatrix (fY∘r0.succAbove∘a.succAbove∘b.succAbove)
      (fY∘r0.succAbove∘a.succAbove∘b.succAbove))*hs
   refine hL.trans (gH _ ?_)
   have hR:(∑p:Fin (2*(n+1)),(-1:R)^p.succ.1*A r0.succ (r0.succ.succAbove p.succ) *
    mJ (A.submatrix (r0.succ.succAbove∘p.succ.succAbove) (r0.succ.succAbove∘p.succ.succAbove))) =
    ∑p:Fin (2*(n+1)),∑b:Fin (2*n+1),(-1:R)^(p.succAbove b).1*(-1:R)^(mP p b).1 *
      A 0 (r0.succAbove (p.succAbove b)).succ *
      A r0.succ (r0.succAbove ((p.succAbove b).succAbove (mP p b))).succ *mJ (A.submatrix
       (fY∘r0.succAbove∘(p.succAbove b).succAbove∘(mP p b).succAbove)
       (fY∘r0.succAbove∘(p.succAbove b).succAbove∘(mP p b).succAbove)):=by
    refine gF rfl fun p _ => ?_
    rw[mJ,fr];refine gF rfl fun b _ => ?_
    obtain⟨s1,s2,_,o⟩:=mQ (R:=R) p b;have a4:(r0.succ.succAbove∘p.succ.succAbove) 0=0:=rfl
    have a0:(r0.succ.succAbove∘p.succ.succAbove) (fY b) =
     (r0.succAbove (p.succAbove b)).succ:=by simp[Fin.succ_succAbove_succ]
    have h:(r0.succ.succAbove∘p.succ.succAbove)∘fY∘b.succAbove =
     fY∘r0.succAbove∘p.succAbove∘b.succAbove:=by
     ext i;simp[Function.comp,Fin.succ_succAbove_succ]
    simp only[submatrix_apply,dt,a4,a0,h,s1,s2,Fin.succ_succAbove_succ,Fin.val_succ,pow_succ]
    rw[o];ring
   rw[hR,<-Fintype.sum_prod_type',<-Fintype.sum_prod_type']
   refine(sum_bij (fun x _ =>(x.1.succAbove x.2,mP x.1 x.2)) (fun _ _ =>gj _)
    (fun⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ he=> ?_) (fun⟨c,d⟩ _ =>⟨(c.succAbove d,mP c d),gj _,
      gY (mQ (R:=R) c d).1 (mQ (R:=R) c d).2.2.1⟩)
    (fun _ _ =>rfl)).symm
   simp only[Prod.mk.injEq] at he
   have e1:a₁=a₂:=by rw[<-(mQ (R:=R) a₁ b₁).1,he.1,he.2,(mQ (R:=R) a₂ b₂).1]
   subst e1;refine gY rfl ?_
   rw[<-(mQ (R:=R) a₁ b₁).2.2.1,he.1,he.2,(mQ (R:=R) a₁ b₂).2.2.1]
  refine⟨L,fun B Z q=> ?_⟩
  rw[Fin.sum_univ_succAbove _ q,Z.2 q,mul_zero,zero_mul,ev]
  let F (a:Fin (2*(n+1))) (b:Fin (2*n+1)):R := -((-1:R)^q.1*((-1:R)^a.1*(-1:R)^b.1) *
    B q (q.succAbove a)*B q (q.succAbove (a.succAbove b)) *
    mJ (B.submatrix (q.succAbove∘a.succAbove∘b.succAbove) (q.succAbove∘a.succAbove∘b.succAbove)))
  have a3:(∑a:Fin (2*(n+1)),(-1:R)^(q.succAbove a).1*B q (q.succAbove a) *
   mJ (B.submatrix (q.succAbove a).succAbove (q.succAbove a).succAbove)) =
   ∑a,∑b,F a b:=by
   refine gF rfl fun a _ => ?_
   obtain⟨s1,s2,_,o⟩:=mQ (R:=R) (N:=2*n+1) q a;rw[ih _ (mL Z _) (mP (N:=2*n+1) q a),fr,fr]
   refine gF rfl fun b _ => ?_
   simp only[F,submatrix_apply,dt,s1]
   rw[show (q.succAbove a).succAbove ((mP (N:=2*n+1) q a).succAbove b) =
    q.succAbove (a.succAbove b) from ir s2 b,
    show (q.succAbove a).succAbove∘(mP (N:=2*n+1) q a).succAbove∘b.succAbove =
     q.succAbove∘a.succAbove∘b.succAbove from funext fun i=>ir s2 _]
   linear_combination (-1:R)^b.1*B q (q.succAbove a) *B q (q.succAbove (a.succAbove b)) *
    mJ (B.submatrix (q.succAbove∘a.succAbove∘b.succAbove) (q.succAbove∘a.succAbove∘b.succAbove))*o
  rw[a3];refine mT F fun a b=> ?_
  obtain⟨s1,s2,_,o⟩:=mQ (R:=R) a b
  dsimp only[F];rw[s1,show q.succAbove∘(a.succAbove b).succAbove∘(mP a b).succAbove =
   q.succAbove∘a.succAbove∘b.succAbove from gH (q.succAbove ∘ ·) s2,o];ring
private lemma mX {m N : ℕ} (g : Fin m → Fin N) (hg : gg g) (k : Fin N) (hk : ∀ i : Fin m, g i ≠ k) :
 ∃(f : { h:Fin (m+1)->Fin N//gg h }) (p:Fin (m+1)),f.1 p=k/\f.1∘p.succAbove=g:=by
 classical
 let s:Finset (Fin N):=insert k (univ.image g);have Z:k∉univ.image g:=by simp[hk]
 have L:s.card=m+1:=by
  rw[card_insert_of_notMem Z,card_image_of_injective _ hg.injective,card_univ,Fintype.card_fin]
 let o:=s.orderEmbOfFin L;have a0:k∈s:=mem_insert_self k _
 obtain⟨p,hp⟩:∃p:Fin (m+1),o p=k:=by
  have:k∈Set.range o:=(by rw[Finset.range_orderEmbOfFin];exact a0);exact this
 refine⟨⟨fun i=>o i,o.strictMono⟩,p,hp,?_⟩
 have a3:gg ((fun i=>o i)∘p.succAbove) :=o.strictMono.comp (gJ p)
 have a4:Set.range ((fun i=>o i)∘p.succAbove)=Set.range g:=by
  ext x;simp only[Set.mem_range,Function.comp_apply];constructor
  · rintro⟨i,rfl⟩;have O:o (p.succAbove i)∈s:=Finset.orderEmbOfFin_mem s L _
    have a6:o (p.succAbove i)≠k:=by rw[<-hp];exact fun h=>gL p i (o.injective h)
    rcases mem_insert.mp O with h|h
    · exact jf h a6
    · simpa using h
  · rintro⟨i,rfl⟩
    have O:g i∈Set.range o:=by
     rw[Finset.range_orderEmbOfFin];exact mem_insert_of_mem (mem_image_of_mem g (gj i))
    obtain⟨q,hq⟩:=O;have a5:q≠p:=fun h=>hk i (by rw[<-hq,h,hp]);obtain⟨j,rfl⟩:=gK a5;exact⟨j,hq⟩
 exact mi a3 hg a4
private lemma mY {R : Type*} [AddCommMonoid R] {m N : ℕ} (F : Fin N → {u : Fin m → Fin N//gg u} → R)
 (o : ∀ (x : Fin N) (g : {u : Fin m → Fin N//gg u}) (i : Fin m), g.1 i = x → F x g = 0) :
 (∑x:Fin N,∑g : { u:Fin m->Fin N//gg u },F x g) =∑h : { v:Fin (m+1)->Fin N//gg v },∑p:Fin (m+1),
   F (h.1 p) ⟨h.1∘p.succAbove,h.2.comp (gJ p)⟩:=by
 classical
 rw[<-sum_product',<-sum_product',<-k6 (univ ×ˢ univ)
  (fun x:Fin N × { u:Fin m->Fin N//gg u }=>∀i,x.2.1 i≠x.1)]
 have h0:(∑x∈(univ ×ˢ univ).filter (fun x:Fin N × { u:Fin m->Fin N//gg u }=>¬ ∀i,x.2.1 i≠x.1),
  F x.1 x.2)=0:=sum_eq_zero fun x hx=>by
  have O:∃i,x.2.1 i=x.1:=by by_contra h;exact(iJ hx).2 fun i e=>h ⟨i,e⟩
  obtain⟨i,L⟩:=O;exact o x.1 x.2 i L
 rw[h0,eu];refine(jm (fun y _ =>(y.1.1 y.2,⟨y.1.1∘y.2.succAbove,y.1.2.comp (gJ y.2)⟩))
  (fun⟨h,p⟩ _ =>iK ⟨mem_product.mpr ⟨gj _,gj _⟩,fun i L=>gL p i (h.2.injective L)⟩)
  (fun⟨h₁,p₁⟩ _ ⟨h₂,p₂⟩ _ heq=> ?_)
  (fun⟨l,g⟩ hlg=> ?_) (fun _ _ =>rfl)).symm
 · have Z:h₁.1 p₁=h₂.1 p₂:=gH Prod.fst heq
   have h2:h₁.1∘p₁.succAbove=h₂.1∘p₂.succAbove:=gH (fun z=>z.2.1) heq
   have he:h₁=h₂:=gX <| mi h₁.2 h₂.2 <| Set.ext fun u =>
    ⟨by rintro⟨i,rfl⟩;exact if hip:i=p₁ then ⟨p₂,hip▸Z.symm⟩ else
     let ⟨j,hj⟩:=gK hip;⟨p₂.succAbove j,hj▸(ir h2 j).symm⟩,
     by rintro⟨i,rfl⟩;exact if hip:i=p₂ then ⟨p₁,hip▸Z⟩ else
      let ⟨j,hj⟩:=gK hip;⟨p₁.succAbove j,hj▸ir h2 j⟩⟩
   subst he;exact gY rfl (h₁.2.injective Z)
 · obtain⟨h,p,hp,hc⟩:=mX g.1 g.2 l (iJ hlg).2;exact⟨(h,p),mem_product.mpr ⟨gj _,gj _⟩,gY hp (gX hc)⟩
private lemma mZ {R : Type*} [CommRing R] :
 ∀{n N:ℕ} (H:Matrix (Fin (2*n)) (Fin N) R) (J:Matrix (Fin N) (Fin N) R),mK J ->mJ (H*J*ad H) =
   ∑f : { g:Fin (2*n)->Fin N//gg g },(H.submatrix id f.1).det*mJ (J.submatrix f.1 f.1)
 | 0,N,H,J,_ =>by
  classical
  let _:Unique { g:Fin 0->Fin N//gg g } :=
   {default:=⟨il,fun i=>il i⟩
    uniq:=fun x=>gX (funext fun i=>il i) }
  rw[Fintype.sum_unique];simp[mJ]
 | n+1,N,H,J,hJ=>by
  classical
  change (∑j:Fin (2*n+1),_)= _
  have a0:(∑j:Fin (2*n+1),(-1:R)^j.1*(H*J*ad H) 0 j.succ *mJ ((H*J*ad H).submatrix
     (fY∘j.succAbove) (fY∘j.succAbove))) =
   ∑j:Fin (2*n+1),∑k:Fin N,∑l:Fin N,∑g : { u:Fin (2*n)->Fin N//gg u },
     H 0 k*J k l*((-1:R)^j.1*H j.succ l *(H.submatrix (fY∘j.succAbove) g.1).det) *
      mJ (J.submatrix g.1 g.1):=by
   refine gF rfl fun j _ => ?_
   have a5:(H*J*ad H).submatrix (fY∘j.succAbove) (fY∘j.succAbove) =
    (H.submatrix (fY∘j.succAbove) id)*J *(H.submatrix (fY∘j.succAbove) id).transpose:=by
    ext a b;simp[dm,fs]
   rw[a5,mZ _ J hJ]
   have a7:(H*J*ad H) 0 j.succ =∑k:Fin N,∑l:Fin N,H 0 k*J k l*H j.succ l:=by
    simp only[dm,transpose_apply,fs];rw[ft]
   rw[a7];simp only[fr,fs];rw[ft];refine gF rfl fun k _ => ?_
   rw[ft];refine gF rfl fun l _ =>gF rfl fun g _ => ?_
   have a6:(H.submatrix (fY∘j.succAbove) id).submatrix id g.1 =H.submatrix (fY∘j.succAbove) g.1:=rfl
   rw[a6];ring
  rw[a0];have a4:(∑j:Fin (2*n+1),∑k:Fin N,∑l:Fin N,∑g : { u:Fin (2*n)->Fin N//gg u },
    H 0 k*J k l*((-1:R)^j.1*H j.succ l *(H.submatrix (fY∘j.succAbove) g.1).det) *
     mJ (J.submatrix g.1 g.1)) =
   ∑k:Fin N,H 0 k*∑l:Fin N,∑g : { u:Fin (2*n)->Fin N//gg u },
     J k l*(H.submatrix fY (Fin.cons l g.1)).det *mJ (J.submatrix g.1 g.1):=by
   rw[ft];refine gF rfl fun k _ => ?_;rw[ft,fr];refine gF rfl fun l _ => ?_
   rw[ft,fr];refine gF rfl fun g _ => ?_
   have a8:(H.submatrix fY (Fin.cons l g.1)).det =∑j:Fin (2*n+1),(-1:R)^j.1*H j.succ l *
     (H.submatrix (fY∘j.succAbove) g.1).det:=by
    rw[j5];refine gF rfl fun j _ => ?_
    rfl
   rw[a8,fr,fs,fr];refine gF rfl fun j _ => ?_;ring
  rw[a4];have L:∀{m:ℕ} (M:Matrix (Fin (m+1)) (Fin N) R) (h:Fin (m+1)->Fin N) (p:Fin (m+1)),
   (M.submatrix id (Fin.cons (h p) (h∘p.succAbove))).det =(-1:R)^p.1*(M.submatrix id h).det:=by
   intro m M h p;rw[j5,det_succ_column _ p,fr];refine gF rfl fun i _ => ?_
   have Z:(-1:R)^p.1*(-1:R)^(i.1+p.1)=(-1:R)^i.1:=by
    have he:p.1+(i.1+p.1)=i.1+2*p.1:=(by omega);rw[<-pow_add,he,pow_add,pow_mul];simp
   have a6:(M.submatrix id (Fin.cons (h p) (h∘p.succAbove))).submatrix i.succAbove fY =
    (M.submatrix id h).submatrix i.succAbove p.succAbove:=rfl
   simp only[submatrix_apply,id_eq,Fin.cons_zero];rw[a6];rw[<-Z];ring
  have a3:∀k:Fin N,(∑l:Fin N,∑g : { u:Fin (2*n)->Fin N//gg u },
    J k l*(H.submatrix fY (Fin.cons l g.1)).det *mJ (J.submatrix g.1 g.1)) =
   ∑h : { v:Fin (2*n+1)->Fin N//gg v },(H.submatrix fY h.1).det *
     ∑p:Fin (2*n+1),(-1:R)^p.1*J k (h.1 p) *
      mJ (J.submatrix (h.1∘p.succAbove) (h.1∘p.succAbove)):=fun k=>by
   rw[mY _ fun l g i hi=>by
    rw[Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i).symm (fun r=>by simp[hi])];ring]
   refine gF rfl fun h _ =>by
    rw[fr];refine gF rfl fun p _ => ?_
    have hd:(H.submatrix fY (Fin.cons (h.1 p) (h.1∘p.succAbove))).det =
     (-1:R)^p.1*(H.submatrix fY h.1).det :=
     L (H.submatrix fY id) h.1 p
    dsimp only;rw[hd];ring
  simp_rw [a3]
  conv_lhs=>arg 2;ext k;rw[fr]
  obtain⟨O,o⟩:=mW (R:=R) n
  rw[mY (fun k (h : { v:Fin (2*n+1)->Fin N//gg v }) =>H 0 k*((H.submatrix fY h.1).det *
    ∑p:Fin (2*n+1),(-1:R)^p.1*J k (h.1 p) *mJ (J.submatrix (h.1∘p.succAbove) (h.1∘p.succAbove))))
   fun k h q hq=>by
    have hz:(∑p:Fin (2*n+1),(-1:R)^p.1*J (h.1 q) (h.1 p) *
     mJ (J.submatrix (h.1∘p.succAbove) (h.1∘p.succAbove)))=0 :=
     o (J.submatrix h.1 h.1) (mL hJ h.1) q
    rw[<-hq,hz,mul_zero,mul_zero]]
  refine gF rfl fun f _ => ?_
  rw[j4,fs];refine gF rfl fun r _ => ?_;dsimp only;rw[O (J.submatrix f.1 f.1) (mL hJ f.1) r]
  have Z:(-1:R)^r.1*(-1:R)^r.1=1:=by rw[<-pow_add,<-two_mul,pow_mul];simp
  have ah:∀a b c d:R,a*(b*c)=a*b*c/\(d*a)*b*(d*c) =(d*d)*(a*(b*c)):=fun _ _ _ _ =>⟨by ring,by ring⟩
  simp only[submatrix_apply,dt,id_eq];symm;rw[(ah (H 0 (f.1 r)) _ _ ((-1:R)^r.1)).2,Z,en];rfl
private lemma m1 {R : Type*} [CommRing R] {n : ℕ}
 (P A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hA : mK A) :
 mJ (P*A*ad P)=P.det*mJ A:=by
 classical
 rw[mZ P A hA];let o : { g:Fin (2*n)->Fin (2*n)//gg g }:=⟨id,strictMono_id⟩;rw[io o]
 · rfl
 · intro x _ hx
   exfalso;apply hx;apply gX
   refine mi x.2 strictMono_id ?_
   have L:Function.Surjective x.1 :=
    ((Fintype.bijective_iff_injective_and_card x.1).mpr ⟨x.2.injective,rfl⟩).2
   ext i;simp[o,L i]
 · intro h;exact jf (gj _) h
private def m2 (R : Type*) [CommRing R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
 fun k l=>if k < l then 1 else if l < k then -1 else 0
private lemma m3 (R : Type*) [CommRing R] (N : ℕ) : mK (m2 R N):=by
 refine⟨fun i j=> ?_,fun i=>by simp[m2]⟩
 simp only[m2];rcases lt_trichotomy i j with h|rfl|h
 · rw[if_pos h,if_neg (lt_asymm h),if_pos h];ring
 · simp
 · rw[if_neg (lt_asymm h),if_pos h,if_pos h]
private lemma m4 (R : Type*) [CommRing R] {m N : ℕ} (f : Fin m → Fin N) (hf : gg f) :
 (m2 R N).submatrix f f=m2 R m:=by
 ext i j;simp only[submatrix_apply,m2,hf.lt_iff_lt]
private lemma m5 (R : Type*) [CommRing R] :
 ∀n:ℕ,mJ (m2 R (2*n))=1
 | 0=>rfl
 | n+1=>by
  change (∑j:Fin (2*n+1),_)=1
  have h:(∑j:Fin (2*n+1),(-1:R)^j.1*m2 R (2*(n+1)) 0 j.succ *mJ ((m2 R (2*(n+1))).submatrix
     (fY∘j.succAbove) (fY∘j.succAbove))) =
   ∑j:Fin (2*n+1),(-1:R)^j.1:=by
   refine gF rfl fun j _ => ?_
   have L:gg (fY∘j.succAbove:Fin (2*n)->Fin (2*(n+1))) :=(Fin.strictMono_succ).comp (gJ j)
   rw[m4 R _ L,m5 R n];have h0:m2 R (2*(n+1)) 0 j.succ=1:=if_pos (Fin.succ_pos j);rw[h0];ring
  rw[h]
  have o:∀m:ℕ,(∑j:Fin (2*m+1),(-1:R)^j.1)=1:=by
   intro m
   induction m with
   | zero=>simp
   | succ m ih =>
    change (∑j:Fin ((2*m+1)+1+1),(-1:R)^j.1)=1;rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only[Fin.val_castSucc,Fin.val_last];rw[ih]
    have Z:(-1:R)^(2*m+1)= -1:=by rw[cg,pow_mul];simp
    have O:(-1:R)^(2*m+1+1)=1:=by have:2*m+1+1=2*(m+1):=(by omega);rw[this,pow_mul];simp
    rw[Z,O];ring
  exact o n
private lemma m6 {R : Type*} [CommRing R] {n N : ℕ} (H : Matrix (Fin (2 * n)) (Fin N) R) :
 mJ (H*m2 R N*ad H) =∑f : { g:Fin (2*n)->Fin N//gg g },(H.submatrix id f.1).det:=by
 rw[mZ H _ (m3 R N)];refine gF rfl fun f _ => ?_;rw[m4 R f.1 f.2,m5 R n,eo]
private lemma m7 {R : Type*} [CommRing R] {m N : ℕ} (H : Matrix (Fin m) (Fin N) R) (i j : Fin m) :
 (H*m2 R N*ad H) i j =∑k:Fin N,∑l∈univ.filter (fun l:Fin N=>k < l),(H i k*H j l-H i l*H j k):=by
 have O:(H*m2 R N*ad H) i j =(∑p∈(univ ×ˢ univ:Finset (Fin N×Fin N)).filter (fun p=>p.1 < p.2),
   H i p.1*H j p.2) -
  (∑p∈(univ ×ˢ univ:Finset (Fin N×Fin N)).filter (fun p=>p.2 < p.1),H i p.1*H j p.2):=by
  simp only[dm,transpose_apply,m2,fs];rw[<-sum_product']
  have o:∀x:Fin N×Fin N,H i x.1*(if x.1 < x.2 then (1:R) else if x.2 < x.1 then -1 else 0)*H j x.2 =
    (if x.1 < x.2 then H i x.1*H j x.2 else 0) - (if x.2 < x.1 then H i x.1*H j x.2 else 0):=by
   rintro⟨a,b⟩;rcases lt_trichotomy a b with h|rfl|h
   · simp[h,lt_asymm h]
   · simp
   · simp[h,lt_asymm h]
  refine(gF rfl fun x _ =>o (x.2,x.1)).trans ?_
  rw[fv,sum_filter,sum_filter]
  congr 1<;>refine jm (fun x _ =>(x.2,x.1)) (fun _ _ =>gj _)
   (fun a _ b _ h=>gY (gH Prod.snd h) (gH Prod.fst h))
   (fun x _ =>⟨(x.2,x.1),gj _,rfl⟩) (fun _ _ =>rfl)
 have L:(∑p∈(univ ×ˢ univ:Finset (Fin N×Fin N)).filter (fun p=>p.2 < p.1),H i p.1*H j p.2) =
  ∑p∈(univ ×ˢ univ:Finset (Fin N×Fin N)).filter (fun p=>p.1 < p.2),H i p.2*H j p.1:=by
  refine jm (fun p _ =>(p.2,p.1)) ?_ ?_ ?_ ?_
  · rintro⟨a,b⟩ h;simpa using h
  · rintro⟨a4,a3⟩ _ ⟨Z,a0⟩ _ h;exact gY (gH Prod.snd h) (gH Prod.fst h)
  · rintro⟨a,b⟩ h;exact⟨(b,a),by simpa using h,rfl⟩
  · rintro⟨a,b⟩ _;rfl
 rw[O,L,<-fv]
 simp_rw [sum_filter,<-sum_product']
private def m8 (s t : ℕ) : Fin (2*s)⊕Fin (2*t)≃Fin (2*(s+t)) :=
 finSumFinEquiv.trans (finCongr (by omega))
private lemma m9 {R : Type*} [CommRing R] :
 ∀{s t:ℕ} (A:Matrix (Fin (2*s)) (Fin (2*s)) R)
  (B:Matrix (Fin (2*t)) (Fin (2*t)) R),mJ ((f4 A 0 0 B).reindex (m8 s t) (m8 s t)) =mJ A*mJ B
 | 0,t,A,B=>by
  have am:mJ A=1:=rfl;rw[am,en]
  have a6:∀(a0 L:ℕ) (hk:a0=L) (Z:Matrix (Fin (2*a0)) (Fin (2*a0)) R) (a3:Matrix (Fin (2*L)) (Fin
   (2*L)) R),
   (∀i:Fin (2*L),∀j:Fin (2*L),Z ⟨i.1,by omega⟩ ⟨j.1,by omega⟩=a3 i j) ->mJ Z=mJ a3:=by
   rintro k _ rfl Z a3 h;exact mM (Matrix.ext h)
  refine a6 (0+t) t (Nat.zero_add t) _ B fun i j=> ?_
  have h1:(m8 0 t).symm ⟨i.1,by omega⟩=Sum.inr i:=by apply (m8 0 t).injective;apply gI;simp[m8]
  have h2:(m8 0 t).symm ⟨j.1,by omega⟩=Sum.inr j:=by apply (m8 0 t).injective;apply gI;simp[m8]
  simp[reindex_apply,submatrix_apply,h1,h2]
 | s+1,t,A,B=>by
  let E:=m8 (s+1) t;let M:=(f4 A 0 0 B).reindex E E
  have h0:E.symm 0=Sum.inl 0:=by apply E.injective;apply gI;simp[E,m8]
  let m':ℕ:=2*(s+1+t)-1;dsimp only[mJ];have ah:mJ M=∑j:Fin (2*s+1),(-1:R)^j.1*A 0 j.succ *mJ ((f4
     (A.submatrix (fY∘j.succAbove) (fY∘j.succAbove)) 0 0 B).reindex
     (m8 s t) (m8 s t)):=by
   have a4:s+1+t=s+t+1:=by omega
   have O:∀(w u:ℕ) (he:w=u+1) (N0:Matrix (Fin (2*w)) (Fin (2*w)) R),mJ N0=∑j:Fin (2*u+1),
     (-1:R)^j.1*N0 ⟨0,by omega⟩ ⟨j.1+1,by omega⟩ *mJ (N0.submatrix
       (fun x:Fin (2*u)=>⟨(j.succAbove x).1+1,by have:=(j.succAbove x).2;omega⟩)
       (fun x:Fin (2*u)=>⟨(j.succAbove x).1+1,by have:=(j.succAbove x).2;omega⟩)):=by
    rintro _ u rfl N0;rfl
   rw[O (s+1+t) (s+t) a4 M];let kN:ℕ:=2*(s+t)+1
   let o:Fin (2*s+1) ↪ Fin kN :=⟨fun j=>⟨j.1,by omega⟩,fun a b h=>gI (by simpa using gH Fin.val h)⟩
   rw[<-sum_subset (subset_univ (univ.map o))]
   · rw[sum_map];refine gF rfl fun j _ => ?_
     have al:E.symm ⟨(o j).1+1,by omega⟩=Sum.inl j.succ:=by
      apply E.injective;apply gI
      rw[Equiv.apply_symm_apply];have hj2:=j.2
      change j.1+1=(finSumFinEquiv (Sum.inl j.succ:Fin (2*(s+1))⊕Fin (2*t))).1
      rw[finSumFinEquiv_apply_left];rfl
     have a8:M ⟨0,by omega⟩ ⟨(o j).1+1,by omega⟩=A 0 j.succ:=by
      have ai:(⟨0,by omega⟩:Fin (2*(s+1+t)))=0:=rfl;simp[M,reindex_apply,ai,h0,al]
     have a7:M.submatrix (fun x:Fin (2*(s+t))=>⟨((o j).succAbove x).1+1,
       by have:=((o j).succAbove x).2;omega⟩)
      (fun x:Fin (2*(s+t))=>⟨((o j).succAbove x).1+1,by have:=((o j).succAbove x).2;omega⟩) =(f4
       (A.submatrix (fY∘j.succAbove) (fY∘j.succAbove)) 0 0 B).reindex
       (m8 s t) (m8 s t):=by
      have a5:∀u:Fin (2*(s+t)),
       E.symm ⟨((o j).succAbove u).1+1,by have:=((o j).succAbove u).2;omega⟩ =
        match (m8 s t).symm u with
        | Sum.inl a=>Sum.inl (j.succAbove a).succ
        | Sum.inr b=>Sum.inr b:=by
       intro u;by_cases hu:u.1<2*s
       · have h1:(m8 s t).symm u=Sum.inl ⟨u.1,hu⟩:=by
          apply (m8 s t).injective;apply gI;simp[m8]
         rw[h1];apply E.injective;apply gI;by_cases aj:u.1 < j.1
         · have ha:((o j).succAbove u).1=u.1:=by
            rw[gN (o j) u (jc aj)];rfl
           have hb:(j.succAbove ⟨u.1,hu⟩).1=u.1:=by rw[gN _ _ (by simp[Fin.lt_def,aj])];rfl
           simp[E,m8,ha,hb]
         · have ha:((o j).succAbove u).1=u.1+1:=by
            rw[gO (o j) u (jd (by omega))];rfl
           have hb:(j.succAbove ⟨u.1,hu⟩).1=u.1+1:=by rw[gO _ _ (by simp[Fin.le_def];omega)];rfl
           simp[E,m8,ha,hb]
       · have h1:(m8 s t).symm u=Sum.inr ⟨u.1-2*s,by omega⟩:=by
          apply (m8 s t).injective;apply gI;simp[m8];omega
         rw[h1];apply E.injective;apply gI
         have ha:((o j).succAbove u).1=u.1+1:=by rw[gO (o j) u (jd (by omega))];rfl
         simp[E,m8,ha];omega
      ext u v;simp only[M,submatrix_apply,reindex_apply,a5 u,a5 v]
      cases (m8 s t).symm u<;>cases (m8 s t).symm v<;>simp
     rw[a8,a7];rfl
   · intro k _ hk
     have hge:2*s+1≤k.1:=by by_contra hlt;exact hk (mem_map.mpr ⟨⟨k.1,by omega⟩,gj _,gI rfl⟩)
     have ak:E.symm ⟨k.1+1,by omega⟩=Sum.inr ⟨k.1+1-2*(s+1),by omega⟩:=by
      apply E.injective;apply gI;simp[E,m8];omega
     have a8:M ⟨0,by omega⟩ ⟨k.1+1,by omega⟩=0:=by
      have ai:(⟨0,by omega⟩:Fin (2*(s+1+t)))=0:=rfl;simp[M,reindex_apply,ai,h0,ak]
     rw[a8];ring
  change mJ M= _;rw[ah]
  simp_rw [m9 _ B]
  change _ =(∑j:Fin (2*s+1),_)*mJ B;rw[fs];refine gF rfl fun j _ =>by ring
private lemma nc {K : Type*} [Field K] :
 ∀{n:ℕ} (A:Matrix (Fin (2*n)) (Fin (2*n)) K),mK A->mJ A≠0->A.det≠0
 | 0,_,_,_ =>by simp
 | n+1,A,hA,hpf=>by
  let C:Matrix (Fin (2*(n+1))) (Fin (2*(n+1))) K:=fun k j =>if h:k=j then 0 else let p:=(gK
   h).choose
    (-1:K)^j.1*(-1:K)^p.1 *mJ (A.submatrix (j.succAbove∘p.succAbove) (j.succAbove∘p.succAbove))
  have Z:A*C=mJ A•(1:Matrix _ _ K):=by
   ext i j;rw[dm];refine Eq.trans (Fin.sum_univ_succAbove (fun k:Fin (2*n+1+1)=>A i k*C k j) j) ?_
   simp only[C,dif_pos rfl,mul_zero,zero_add,Matrix.smul_apply,one_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero]
   have o:(∑p:Fin (2*n+1),A i (j.succAbove p)*C (j.succAbove p) j) =
    (-1:K)^j.1*∑p:Fin (2*n+1),(-1:K)^p.1*A i (j.succAbove p) *
     mJ (A.submatrix (j.succAbove∘p.succAbove) (j.succAbove∘p.succAbove)):=by
    rw[fr];refine gF rfl fun p _ => ?_;have O:j.succAbove p≠j:=gL j p;simp only[C,dif_neg O]
    rw[show (gK O).choose=p from Fin.succAbove_right_injective (gK O).choose_spec];ring
   simp only[C] at o;rw[o];by_cases L:i=j
   · subst L;rw[if_pos rfl,(mW n).1 A hA i]
   · rw[if_neg L];obtain⟨q,rfl⟩:=gK L
     have:=(mW n).2 (A.submatrix j.succAbove j.succAbove) (mL hA _) q
     simp only[submatrix_apply,dt] at this;rw[this,mul_zero]
  have hd:=gH Matrix.det Z;rw[ag,Matrix.det_smul,det_one,eo,Fintype.card_fin] at hd
  exact fun h0=>gr (2*(n+1)) hpf (by rw[<-hd,h0,zero_mul])
private lemma nd {K : Type*} [Field K] {s t : ℕ} (ht : 1 ≤ t)
 (A : Matrix (Fin (2 * s)) (Fin (2 * s)) K) (hA : mK A) (an : mJ A ≠ 0)
 (Z : Matrix (Fin (2 * t)) (Fin (2 * t)) K) (hZ : mK Z) (W : Matrix (Fin (2 * t)) (Fin (2 * s)) K) :
 let O:=fun(m:ℕ) (Z':Matrix (Fin (2*m)) (Fin (2*m)) K) (L:Matrix (Fin (2*m)) (Fin (2*s)) K) =>
  (f4 Z' L (-ad L) A).reindex (m8 m s) (m8 m s)
 let ai:Matrix (Fin (2*t)) (Fin (2*t)) K:=fun a b =>mJ (O 1 !![0,Z a b;-Z a b,0] (of ![W a,W b]))
 mJ ai=(mJ A)^(t-1)*mJ (O t Z W):=by
 intro O ai;have al:A.det≠0:=nc A hA an;have a5:IsUnit A.det:=iy al;have aD:A*A⁻¹ =1:=jo A a5
 have ah:A⁻¹*A=1:=nonsing_inv_mul A a5;have aB:(ad A)= -A:=by ext i j;exact hA.1 j i
 have a6:A⁻¹.transpose= -A⁻¹ :=by
  have h1:(ad A)*A⁻¹.transpose=1:=by rw[<-Matrix.transpose_mul,ah,Matrix.transpose_one]
  rw[aB,Matrix.neg_mul] at h1;have h2:A*(-A⁻¹.transpose)=1:=by rw[Matrix.mul_neg];exact h1
  have h3:=gH (A⁻¹ * ·) h2;rw[<-ax,ah,Matrix.one_mul,au] at h3;have h4:=gH Neg.neg h3;simpa using h4
 have a0:∀(m:ℕ) (Z':Matrix (Fin (2*m)) (Fin (2*m)) K) (aq:mK Z') (L:Matrix (Fin (2*m)) (Fin (2*s))
  K),
  mJ (O m Z' L)=mJ (Z'+L*A⁻¹*ad L)*mJ A:=by
  intro m Z' aq L;let E:=m8 m s
  let o:=f4 (1:Matrix (Fin (2*m)) (Fin (2*m)) K) (-(L*A⁻¹)) 0 (1:Matrix (Fin (2*s)) (Fin (2*s)) K)
  let P:=o.reindex E E;have ak:P.det=1:=by rw[det_reindex_self];simp[o]
  have a3:mK (O m Z' L):=by
   refine⟨fun u v=> ?_,fun u=> ?_⟩
   · simp only[O,reindex_apply,submatrix_apply]
     cases E.symm u<;>cases E.symm v <;>
      simp only[Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
       Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,
       transpose_apply,neg_neg]
     · exact aq.1 _ _
     · exact hA.1 _ _
   · simp only[O,reindex_apply,submatrix_apply]
     cases E.symm u<;>simp[aq.2,hA.2]
  have a8:(ad o)=f4 1 0 (A⁻¹*ad L) 1:=by simp[o,Matrix.fromBlocks_transpose,Matrix.transpose_mul,a6]
  have a7:o*f4 Z' L (-ad L) A*ad o =f4 (Z'+L*A⁻¹*ad L) 0 0 A:=by
   rw[a8];have av:L +-(L*A⁻¹)*A=0:=by rw[Matrix.neg_mul,ax,ah,au,add_neg_cancel]
   have ar : -ad L+A*(A⁻¹*ad L)=0:=by rw[<-ax,aD,Matrix.one_mul,neg_add_cancel]
   have aw:Z' +-(L*A⁻¹) *-ad L=Z'+L*A⁻¹*ad L:=by rw[Matrix.neg_mul,Matrix.mul_neg,neg_neg]
   simp only[o,Matrix.fromBlocks_multiply,Matrix.one_mul,au,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,av,ar,aw]
  have aj:P*O m Z' L*ad P =(f4 (Z'+L*A⁻¹*ad L) 0 0 A).reindex E E:=by
   have:P*O m Z' L*ad P =(o*f4 Z' L (-ad L) A*ad o).reindex E E:=by
    ext u v;simp only[P,O,dm,reindex_apply,submatrix_apply,transpose_apply]
    rw[<-E.symm.sum_comp];refine gF rfl fun x _ => ?_;rw[<-E.symm.sum_comp]
   rw[this,a7]
  have h:=m1 P (O m Z' L) a3;rw[ak,en,aj,m9] at h;exact h.symm
 have a4:ai=mJ A•(Z+W*A⁻¹*ad W):=by
  ext a b
  have aA:mK !![0,Z a b;-Z a b,0]:=by
   refine⟨fun i j=> ?_,fun i=> ?_⟩
   · fin_cases i<;>fin_cases j<;>simp
   · fin_cases i<;>simp
  change mJ (O 1 !![0,Z a b;-Z a b,0] (of ![W a,W b]))= _;rw[a0 1 _ aA _]
  have ao:∀M:Matrix (Fin (2*1)) (Fin (2*1)) K,mJ M=M 0 1:=fun M=>by simp[mJ]
  rw[ao]
  have ap:(of ![W a,W b]*A⁻¹*(of ![W a,W b]).transpose) 0 1 =(W*A⁻¹*ad W) a b:=by
   simp only[dm,transpose_apply,of_apply];rfl
  simp only[Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,ap,of_apply,
   cons_val_zero,cons_val_one]
  ring
 rw[a4,mN,a0 t Z hZ W];have am:(mJ A)^t=(mJ A)^(t-1)*mJ A:=by conv_lhs=>rw[show t=t-1+1 by omega,cg]
 rw[am];ring
private def nf (m r : ℕ) (h : Fin (2 * r) → ℕ) :
 Matrix (Fin (2*r)) (Fin (m+2*r)) ℤ :=
 fun i k =>ly ((h i:ℤ)-1+(m:ℤ)+(i:ℤ)-(k:ℤ))
   ((m:ℤ)+(i:ℤ)-(k:ℤ))
private def ng (m r : ℕ) (h : Fin (2 * r) → ℕ) :
 Matrix (Fin (2*r)) (Fin (2*r)) ℤ :=
 nf m r h*m2 ℤ (m+2*r)*(nf m r h).transpose
private def nh {l : ℕ} (h : Fin l → ℕ) : Fin (2*((l+1)/2))->ℕ :=
 fun i=>if hi:i.1 < l then h ⟨i.1,hi⟩ else 0
private lemma mh1_ni1 {l : ℕ} (O : Fin l → ℕ) (m : ℕ)
 (ak : ∀ (i : Fin l) (k : Fin (m + 2 * ((l + 1) / 2))),
  (Nat.card (lZ (1, ((k : ℕ) : ℤ)) ((O i : ℤ), (m : ℤ) + (i : ℤ))) : ℤ) =
  ly ((O i : ℤ) - 1 + (m : ℤ) + (i : ℤ) - ((k : ℕ) : ℤ)) ((m : ℤ) + (i : ℤ) - ((k : ℕ) : ℤ))) :
 (∑ f : { g : Fin (2 * ((l + 1) / 2)) → Fin (m + 2 * ((l + 1) / 2)) // gg g },
  ((nf m ((l + 1) / 2) (nh O)).submatrix id f.1).det) =
  ∑ f : { g : Fin l → Fin (m + 2 * ((l + 1) / 2)) // gg g },
   Matrix.det fun i j : Fin l =>
    (Nat.card (lZ (1, ((f.1 j : ℕ) : ℤ)) ((O i : ℤ), (m : ℤ) + (i : ℤ))) : ℤ) := by
 classical
 set r:ℕ:=(l+1)/2;set N:ℕ:=m+2*r;let av:=nh O;let H:=nf m r av
 let a4:Fin N->lk:=fun k=>(1,(k:ℤ));let a8:Fin l->lk:=fun i=>((O i:ℤ),(m:ℤ)+(i:ℤ))
 by_cases bu:l=2*r
 · let el:Fin l≃Fin (2*r):=finCongr bu
   refine jm (fun f _ =>⟨f.1∘el,f.2.comp (fun a b h=>h)⟩) (fun _ _ =>gj _)
    (fun ap _ aT _ h=>gX <| funext fun i=>by
     simpa[el] using ir (gH Subtype.val h) (el.symm i))
    (fun g _ =>⟨⟨g.1∘el.symm,g.2.comp (fun a b h=>h)⟩,gj _,gX <| funext fun i=>by simp[el]⟩)
    fun f _ => ?_
   rw[<-det_reindex_self el.symm (H.submatrix id f.1)];congr 1;ext i j
   dsimp only[reindex_apply,submatrix_apply,Function.comp_apply,id_eq,
    Equiv.symm_symm]
   rw[ak i (f.1 (el j))];simp[H,nf,av,nh,el,i.2]
 · have bL:l+1=2*r:=by omega
   have ah:∀k:Fin N,H ⟨2*r-1,by omega⟩ k=if k.1=N-1 then 1 else 0:=by
    intro k;have cV:av ⟨2*r-1,by omega⟩=0:=by simp only[av,nh];rw[dif_neg (by omega)]
    simp only[H,nf,cV,dW,zero_sub]
    have bv:(-1:ℤ)+(m:ℤ)+((2*r-1:ℕ):ℤ)-(k:ℤ) = -1+((m:ℤ)+((2*r-1:ℕ):ℤ)-(k:ℤ)):=(by ring);rw[bv,lJ]
    have hk2:=k.2;by_cases cu:k.1=N-1
    · rw[if_pos cu,if_pos (by omega)]
    · rw[if_neg cu,if_neg (by omega)]
   have cA:N=m+l+1:=by omega
   have aI:∀f : { g:Fin (2*r)->Fin N//gg g },(H.submatrix id f.1).det =
     if (f.1 ⟨2*r-1,by omega⟩).1=N-1 then
      Matrix.det (fun i j:Fin l =>(Nat.card (lZ (a4 (f.1 ⟨j.1,by omega⟩)) (a8 i)):ℤ))
     else 0:=by
    intro f;let e:Fin (l+1)≃Fin (2*r):=finCongr bL
    have cU:(H.submatrix id f.1).det=((H.submatrix id f.1).submatrix e e).det:=by
     simpa using (det_reindex_self e.symm (H.submatrix id f.1)).symm
    rw[cU,j6 _ (Fin.last l)];by_cases bc:(f.1 ⟨2*r-1,by omega⟩).1=N-1
    · rw[if_pos bc,io (Fin.last l)]
      · have bg:(-1:ℤ)^((Fin.last l).1+(Fin.last l).1)=1:=by
         rw[<-two_mul,pow_mul];simp
        have aM:((H.submatrix id f.1).submatrix e e) (Fin.last l) (Fin.last l)=1:=by
         change H ⟨l,by omega⟩ (f.1 ⟨l,by omega⟩)=1
         have bk:(⟨l,by omega⟩:Fin (2*r))=⟨2*r-1,by omega⟩ :=gI (by dsimp only;omega)
         rw[bk,ah,if_pos bc]
        rw[bg,aM,en,en];congr 1;ext i j;rw[ak i (f.1 ⟨j.1,by omega⟩)]
        have cX:av ⟨i.1,by omega⟩=O i:=by simp only[av,nh,dif_pos i.2]
        have dl:e i.castSucc=⟨i.1,by omega⟩:=gI rfl;have dk:e j.castSucc=⟨j.1,by omega⟩:=gI rfl
        simp only[submatrix_apply,a9,id_eq,dl,dk,H,nf,cX]
      · intro j _ d6;have hjv:j.1 < l:=Fin.val_lt_last d6
        have bW:(f.1 (e j)).1 < N-1:=by
         have al:f.1 (e j) < f.1 ⟨2*r-1,by omega⟩ :=f.2 (jc (by omega))
         have:(f.1 (e j)).1<(f.1 ⟨2*r-1,by omega⟩).1:=al;omega
        have aM:((H.submatrix id f.1).submatrix e e) (Fin.last l) j=0:=by
         change H ⟨l,by omega⟩ (f.1 (e j))=0
         have bk:(⟨l,by omega⟩:Fin (2*r))=⟨2*r-1,by omega⟩ :=gI (by dsimp only;omega)
         rw[bk,ah,if_neg (by omega)]
        rw[aM];ring
      · intro ch;exact jf (gj _) ch
    · rw[if_neg bc];refine sum_eq_zero fun j _ => ?_
      have bE:=j.2
      have bW:(f.1 (e j)).1 < N-1:=by
       have aL:f.1 (e j) ≤ f.1 ⟨2*r-1,by omega⟩ :=f.2.monotone (jd (by change j.1≤2*r-1;omega))
       have h1:(f.1 (e j)).1≤(f.1 ⟨2*r-1,by omega⟩).1:=aL;have h2:=(f.1 ⟨2*r-1,by omega⟩).2;omega
      have aM:((H.submatrix id f.1).submatrix e e) (Fin.last l) j=0:=by
       change H ⟨l,by omega⟩ (f.1 (e j))=0
       have bk:(⟨l,by omega⟩:Fin (2*r))=⟨2*r-1,by omega⟩ :=gI (by dsimp only;omega)
       rw[bk,ah,if_neg (by omega)]
      rw[aM];ring
   rw[gF rfl fun f _=>aI f,<-sum_filter]
   let aO:=(univ:Finset { g:Fin l->Fin N//gg g }).filter fun g=>∀j:Fin l,(g.1 j).1 < N-1
   have aB:(∑g : { u:Fin l->Fin N//gg u },
    Matrix.det fun i j:Fin l=>(Nat.card (lZ (a4 (g.1 j)) (a8 i)):ℤ)) =∑g∈aO,
     Matrix.det fun i j:Fin l=>(Nat.card (lZ (a4 (g.1 j)) (a8 i)):ℤ):=by
    rw[<-k6 univ (fun g : { u:Fin l->Fin N//gg u }=>∀j:Fin l,(g.1 j).1 < N-1)]
    suffices hz:(∑g∈univ.filter (fun g : { u:Fin l->Fin N//gg u }=>¬ ∀j:Fin l,(g.1 j).1 < N-1),
     Matrix.det fun i j:Fin l =>(Nat.card (lZ (a4 (g.1 j)) (a8 i)):ℤ))=0 by
     rw[hz,eu]
    refine sum_eq_zero fun g hg=> ?_
    have b4:=(iJ hg).2
    have dj:∃j:Fin l,¬(g.1 j).1 < N-1:=by
     by_contra h;exact b4 fun j=>by by_contra hj;exact h ⟨j,hj⟩
    obtain⟨j,hj⟩:=dj
    have bw:∀i:Fin l,(Nat.card (lZ (a4 (g.1 j)) (a8 i)):ℤ)=0:=by
     intro i;rw[ak,lE];have d9:=i.2;omega
    exact det_eq_zero_of_column_eq_zero j bw
   rw[aB]
   refine jm (fun f _ =>⟨fun j:Fin l=>f.1 ⟨j.1,by omega⟩,fun a b aS=>f.2 (jc aS)⟩) ?_ ?_ ?_ ?_
   · intro f hf;have bc:(f.1 ⟨2*r-1,by omega⟩).1=N-1:=(iJ hf).2;refine iK ⟨gj _,fun j=> ?_⟩
     have bc:(f.1 ⟨2*r-1,by omega⟩).1=N-1:=(iJ hf).2;have bE:=j.2
     have al:(f.1 ⟨j.1,by omega⟩).1<(f.1 ⟨2*r-1,by omega⟩).1 :=f.2 (jc (by omega));exact bc▸al
   · intro ap bq aT bp bv;have h1:(ap.1 ⟨2*r-1,by omega⟩).1=N-1:=(iJ bq).2
     have h2:(aT.1 ⟨2*r-1,by omega⟩).1=N-1:=(iJ bp).2;apply gX;funext i;by_cases d7:i.1 < l
     · exact ir (gH Subtype.val bv) ⟨i.1,d7⟩
     · have d9:=i.2;have c0:i=⟨2*r-1,by omega⟩:=gI (by dsimp only;omega)
       rw[c0];exact gI (h1.trans h2.symm)
   · intro g hg;have dd:=(iJ hg).2
     refine⟨⟨fun i:Fin (2*r) =>if hi:i.1 < l then g.1 ⟨i.1,hi⟩ else ⟨N-1,by omega⟩,?_⟩,?_,?_⟩
     · intro a b aS;have b9:a.1 < b.1:=aS;by_cases hb:b.1 < l
       · have ha:a.1 < l:=(by omega);simp only[ha,hb,↓reduceDIte];exact g.2 (jc b9)
       · have ha:a.1 < l:=(by omega);simp only[ha,hb,↓reduceDIte,Fin.lt_def];exact dd ⟨a.1,ha⟩
     · refine iK ⟨gj _,?_⟩
       have cY:¬(2*r-1 < l):=(by omega);simp[cY]
     · apply gX;funext j;simp[j.2]
   · intro _ _;rfl
private lemma mh1_ni2 {l N : ℕ} (O : Fin l → ℕ) (m : ℕ) (a3 : mB O)
 (a4 : Fin N → lk) (ha4 : a4 = fun k : Fin N => (1, ((k : ℕ) : ℤ))) :
 ∀(f:Fin l->Fin N) (y:∀i:Fin l,Fin (O i-1)->ℤ) (_:∀i,Monotone (y i))
 (_:∀(i:Fin l) (d:Fin (O i-1)),((f i:ℕ):ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ))
 (_:∀i:Fin l,(i:ℤ)≤((f i:ℕ):ℤ)/\((f i:ℕ):ℤ)≤(m:ℤ)+(i:ℤ)),(gg f/\∀L o:Fin l,L < o ->
  mc (a4 (f L)) (a4 (f o))
   (mm ((f L:ℕ):ℤ) ((m:ℤ)+(L:ℤ)) (y L))
   (mm ((f o:ℕ):ℤ) ((m:ℤ)+(o:ℤ)) (y o))) ↔
 (∀(i:Fin l) (hi:i.1+1 < l) (d:ℕ) (hd:d < O ⟨i.1+1,hi⟩),y i ⟨d,by
   have:=a3.1 (show i < ⟨i.1+1,hi⟩ from jc (hC _))
   omega⟩ <
  if an:d=0 then ((f ⟨i.1+1,hi⟩:ℕ):ℤ)
  else y ⟨i.1+1,hi⟩ ⟨d-1,by omega⟩):=by
 subst ha4;intro f y aw ao am;constructor
 · rintro⟨hf,aY⟩ i hi d hd;let o:Fin l:=⟨i.1+1,hi⟩;have aP:i < o:=jc (hC i.1)
   have bC:O ⟨i.1+1,hi⟩ < O i:=a3.1 aP;have dn:d < O i-1:=(by omega);by_contra b4
   have bY:∀(c:ℕ) (hc:c < O ⟨i.1+1,hi⟩),
    (if ce:c=0 then ((f o:ℕ):ℤ) else y o ⟨c-1,by change c-1 < O ⟨i.1+1,hi⟩-1;omega⟩) ≤
     y i ⟨c,by omega⟩->False:=by
    intro c
    induction c with
    | zero =>
     intro hc aL;simp only[↓reduceDIte] at aL;let v:lk:=(1,((f o:ℕ):ℤ));apply aY i o aP v
     · rw[mv _ _ _ (y i) (aw i) (ao i) (am i).2];have di:(f i).1<(f o).1:=hf aP
       exact⟨0,iw _,by simp[v],by simp[v];omega,
        by simp only[show 0 < O i-1 by omega,↓reduceDIte,v];exact aL⟩
     · rw[mv _ _ _ (y o) (aw o) (ao o) (am o).2];refine⟨0,iw _,by simp[v],by simp[v],?_⟩
       by_cases cl:0 < O o-1
       · simp only[cl,↓reduceDIte,v];exact(ao o ⟨0,cl⟩).1
       · simp only[cl,↓reduceDIte,v];exact(am o).2
    | succ c ih =>
     intro hc aL;have cc:c < O o-1:=by change c < O ⟨i.1+1,hi⟩-1;omega
     have cd:c < O i-1:=(by omega);simp only[Nat.add_one_ne_zero,↓reduceDIte,bm] at aL
     by_cases bi:y o ⟨c,cc⟩ < y i ⟨c,cd⟩
     · refine ih (by omega) (gA ?_ (iq bi))
       by_cases ce:c=0
       · subst ce;simp only[↓reduceDIte];exact(ao o ⟨0,by omega⟩).1
       · simp only[ce,↓reduceDIte];exact aw o (jd (by omega))
     · let v:lk:=(1+((c+1:ℕ):ℤ),y o ⟨c,by omega⟩);apply aY i o aP v
       · rw[mv _ _ _ (y i) (aw i) (ao i) (am i).2]
         exact⟨c+1,by omega,rfl,by simp only[Nat.add_one_ne_zero,↓reduceDIte,bm,v];omega,
          by simp only[show c+1 < O i-1 by omega,↓reduceDIte];exact aL⟩
       · rw[mv _ _ _ (y o) (aw o) (ao o) (am o).2];refine⟨c+1,by omega,rfl,by simp[v],?_⟩
         by_cases h2:c+1 < O o-1
         · simp only[h2,↓reduceDIte,v];exact aw o (jd (by omega))
         · simp only[h2,↓reduceDIte,v];exact(ao o ⟨c,by omega⟩).2
   exact bY d hd (le_of_not_gt b4)
 · intro aR
   have bj:∀(L o:Fin l) (d8:L < o) (d:ℕ) (hd:d≤O o-1),y L ⟨d,by have:=a3.1 d8;have:=a3.2 o;omega⟩ <
     (if an:d=0 then ((f o:ℕ):ℤ) else y o ⟨d-1,by omega⟩):=by
    intro L o al
    have b8:∀(s:ℕ) (hs:L.1+(s+1) < l) (d:ℕ) (hd:d < O ⟨L.1+(s+1),hs⟩),y L ⟨d,by
      have:=a3.1 (show L < ⟨L.1+(s+1),hs⟩ from jc (by omega))
      omega⟩ < (if an:d=0 then ((f ⟨L.1+(s+1),hs⟩:ℕ):ℤ)
       else y ⟨L.1+(s+1),hs⟩ ⟨d-1,by omega⟩):=by
     intro s
     induction s with
     | zero=>intro hs d hd;exact aR L hs d hd
     | succ s ih =>
      intro hs d hd;have bb:L.1+(s+1) < l:=(by omega);let im:Fin l:=⟨L.1+(s+1),bb⟩
      have ct:O ⟨L.1+(s+1+1),hs⟩ < O im :=a3.1 (jc (hC _));have h1:=ih bb d (lt_trans hd ct)
      have h2:=aR im hs d hd
      have bN:(if an:d=0 then ((f im:ℕ):ℤ) else y im ⟨d-1,by omega⟩) ≤y im ⟨d,by omega⟩:=by
       by_cases an:d=0
       · subst an;simp only[↓reduceDIte];exact(ao im ⟨0,by omega⟩).1
       · simp only[an,↓reduceDIte];exact aw im (jd (by omega))
      exact gB h1 (gA bN (iq h2))
    intro d hd;have cr:=a3.2 o;have bT:L.1 < o.1:=al;let s:ℕ:=o.1-L.1-1
    have aW:L.1+(s+1)=o.1:=(by omega);have hs:L.1+(s+1) < l:=aW▸o.2
    have aF:(⟨L.1+(s+1),hs⟩:Fin l)=o:=gI aW;have hr:=b8 s hs d (by rw[aF];omega);by_cases an:d=0
    · subst an;simp only[↓reduceDIte,aF] at hr ⊢;exact hr
    · simp only[an,↓reduceDIte] at hr ⊢
      have bx:∀(k:Fin l) (hk:k=o) (bH:d-1 < O k-1) (bG:d-1 < O o-1),y k ⟨d-1,bH⟩=y o ⟨d-1,bG⟩:=by
       rintro _ rfl _ _;rfl
      rwa[bx ⟨L.1+(s+1),hs⟩ aF _ _] at hr
   refine⟨?_,?_⟩
   · intro L o al;have h0:=bj L o al 0 (iw _);simp only[↓reduceDIte] at h0
     have hf1:=(ao L ⟨0,by have:=a3.1 al;have:=a3.2 o;omega⟩).1;exact jc (by omega)
   · intro L o al v cp co;rw[mv _ _ _ (y L) (aw L) (ao L) (am L).2] at cp
     rw[mv _ _ _ (y o) (aw o) (ao o) (am o).2] at co;obtain⟨ba,dn,hx1,_,cS⟩:=cp
     obtain⟨cn,ca,hx2,hl2,_⟩:=co;have c9:ba=cn:=(by omega);subst c9
     have bO:ba < O L-1:=by have:=a3.1 al;have:=a3.2 o;omega
     simp only[bO,↓reduceDIte] at cS;have ho:=bj L o al ba ca;omega
private lemma ni {l : ℕ} (O : Fin l → ℕ) (m : ℕ) (a3 : mB O) :
 (Nat.card (mE O m):ℤ) =mJ (ng m ((l+1)/2) (nh O)):=by
 classical
 set r:ℕ:=(l+1)/2;set N:ℕ:=m+2*r;let av:=nh O;let H:=nf m r av
 change (Nat.card (mE O m):ℤ)=mJ (H*m2 ℤ N*ad H);rw[m6 H];let a4:Fin N->lk:=fun k=>(1,(k:ℤ))
 let a8:Fin l->lk:=fun i=>((O i:ℤ),(m:ℤ)+(i:ℤ))
 have ak:∀(i:Fin l) (k:Fin N),(Nat.card (lZ (a4 k) (a8 i)):ℤ) =ly ((O i:ℤ)-1+(m:ℤ)+(i:ℤ)-(k:ℤ))
    ((m:ℤ)+(i:ℤ)-(k:ℤ)):=by
  intro i k;have aK:0 < O i:=a3.2 i;rw[ma];simp only[a4,a8];by_cases aL:(k:ℤ)≤(m:ℤ)+(i:ℤ)
  · rw[if_pos ⟨by omega,aL⟩];set s:ℕ:=((m:ℤ)+(i:ℤ)-(k:ℤ)).toNat
    have hs:(m:ℤ)+(i:ℤ)-(k:ℤ)=(s:ℤ):=by omega
    have bK:(O i:ℤ)-1+(m:ℤ)+(i:ℤ)-(k:ℤ) =(((O i-1)+s:ℕ):ℤ):=(by omega);rw[hs,bK,lG];congr 2;omega
  · rw[if_neg (by omega),lE _ _ (by omega)]
 rw[mh1_ni1 O m ak];have aD:∀f : { g:Fin l->Fin N//gg g },
  (Matrix.det fun i j:Fin l=>(Nat.card (lZ (a4 (f.1 j)) (a8 i)):ℤ)) =
   (Nat.card { w:∀j:Fin l,lZ (a4 (f.1 j)) (a8 j) // ∀a0 Z:Fin l,a0 < Z ->
     mc (a4 (f.1 a0)) (a4 (f.1 Z)) (w a0).1 (w Z).1 } : ℤ):=by
  intro f;symm;refine ml (a4∘f.1) a8 fun L o a0 Z hi hj bf be=> ?_
  apply mh _ _ _ _ bf.1 be.1 bf.2 be.2
  · simp[a4]
  · have:=f.2 hj;simp[a4];omega
  · have:=a3.1 hi;simp[a8];omega
  · simp[a8];omega
 rw[gF rfl fun f _=>aD f]
 let ar:=Σ f : { g:Fin l->Fin N//gg g },
  { w:∀j:Fin l,lZ (a4 (f.1 j)) (a8 j) // ∀a0 Z:Fin l,a0 < Z ->
     mc (a4 (f.1 a0)) (a4 (f.1 Z)) (w a0).1 (w Z).1 }
 let _:∀f : { g:Fin l->Fin N//gg g },Finite { w:∀j:Fin l,lZ (a4 (f.1 j)) (a8 j) //
   ∀a0 Z:Fin l,a0 < Z ->mc (a4 (f.1 a0)) (a4 (f.1 Z)) (w a0).1 (w Z).1 }:=fun f=>by
  let _:∀j:Fin l,Finite (lZ (a4 (f.1 j)) (a8 j)) :=fun j=>mb _ _;infer_instance
 let _:∀f : { g:Fin l->Fin N//gg g },Fintype { w:∀j:Fin l,lZ (a4 (f.1 j)) (a8 j) // ∀a0 Z:Fin l,a0
  < Z ->
    mc (a4 (f.1 a0)) (a4 (f.1 Z)) (w a0).1 (w Z).1 } :=
  fun _ =>kR _
 let _:Fintype ar:=Sigma.instFintype
 have bJ:(∑f : { g:Fin l->Fin N//gg g },(Nat.card { w:∀j:Fin l,lZ (a4 (f.1 j)) (a8 j) //
   ∀a0 Z:Fin l,a0 < Z ->mc (a4 (f.1 a0)) (a4 (f.1 Z)) (w a0).1 (w Z).1 } : ℤ)) =
  (Nat.card ar:ℤ):=by
  simp only[fE];rw[Fintype.card_sigma,Nat.cast_sum]
 rw[bJ];congr 1;have du:m+l≤N:=by omega
 have aj:=mh1_ni2 O m a3 a4 rfl;clear ak aD bJ;clear_value av H
 refine jJ
  {toFun:=fun x =>
   let f:Fin l->Fin N:=fun i =>⟨(m-x.1 i.1 i.1)+i.1,by have:=i.2;omega⟩
   let y:∀i:Fin l,Fin (O i-1)->ℤ :=fun i d=>((m-x.1 i.1 (i.1+1+d.1):ℕ):ℤ)+(i:ℤ)
   have am:∀i:Fin l,(i:ℤ)≤((f i:ℕ):ℤ)/\((f i:ℕ):ℤ)≤(m:ℤ)+(i:ℤ) :=fun i=>by dsimp[f];omega
   have aw:∀i,Monotone (y i):=fun i a b aS=>by
    have b9:a.1≤b.1:=aS;have ha2:=a.2;have bd:=b.2
    have hr:=x.2.2.2.1 i (i.1+1+a.1) (i.1+1+b.1) (by omega) (by omega) (by omega)
    have h1:=x.2.2.1 i.1 (i.1+1+a.1) ⟨i.2,by omega,by simp only[Fin.eta];omega⟩
    have h2:=x.2.2.1 i.1 (i.1+1+b.1) ⟨i.2,by omega,by simp only[Fin.eta];omega⟩;dsimp[y];omega
   have ao:∀i d,((f i:ℕ):ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ):=fun i d=>by
    have ca:=d.2;have hr:=x.2.2.2.1 i i.1 (i.1+1+d.1) (ip _) (by omega) (by omega)
    have h1:=x.2.2.1 i.1 i.1 ⟨i.2,ip _,by simp only[Fin.eta];omega⟩
    have h2:=x.2.2.1 i.1 (i.1+1+d.1) ⟨i.2,by omega,by simp only[Fin.eta];omega⟩;dsimp[f,y];omega
   have aX:gg f/\∀L o:Fin l,L < o ->mc (a4 (f L)) (a4 (f o)) (mm ((f L:ℕ):ℤ) ((m:ℤ)+(L:ℤ)) (y L))
     (mm ((f o:ℕ):ℤ) ((m:ℤ)+(o:ℤ)) (y o)):=by
    refine(aj f y aw ao am).mpr fun i hi d hd=> ?_
    let o:Fin l:=⟨i.1+1,hi⟩;have bB:O ⟨i.1+1,hi⟩ < O i:=a3.1 (jc (hC i.1))
    have hc:x.1 (i.1+1) (i.1+1+d)≤x.1 i.1 (i.1+1+d) :=x.2.2.2.2 i o (i.1+1+d) (jd (Nat.le_succ i.1))
      (by omega) (by omega) (by change i.1+1≤_;omega)
      (by change i.1+1+d < i.1+1+O ⟨i.1+1,hi⟩;omega)
    have aZ:=x.2.2.1 i.1 (i.1+1+d) ⟨i.2,by omega,by simp only[Fin.eta];omega⟩
    have bd:=x.2.2.1 (i.1+1) (i.1+1+d) ⟨hi,by omega,by omega⟩;by_cases an:d=0
    · subst an;simp only[↓reduceDIte];dsimp[f,y];simp only[add_zero] at hc aZ bd ⊢;omega
    · simp only[an,↓reduceDIte];dsimp[f,y];have c8:i.1+1+1+(d-1)=i.1+1+d:=(by omega);rw[c8];omega
   ⟨⟨f,aX.1⟩,⟨fun i=>⟨mm ((f i:ℕ):ℤ) ((m:ℤ)+(i:ℤ)) (y i),by
    have hp:=mn 1 ((f i:ℕ):ℤ) ((m:ℤ)+(i:ℤ)) (y i) (aw i) (ao i) (am i).2;have aK:=a3.2 i
    have aN:(1+((O i-1:ℕ):ℤ),(m:ℤ)+(i:ℤ))=a8 i :=gY (by dsimp[a8];omega) rfl
    rwa[aN] at hp⟩,aX.2⟩⟩
   invFun:=fun t =>
    let f:=t.1.1;let w:=t.2.1;let y:∀i:Fin l,Fin (O i-1)->ℤ :=fun i d=>mq ((f i:ℕ):ℤ) (w i).1 d.1
    have a6:∀i,Monotone (y i) /\(∀d,((f i:ℕ):ℤ)≤y i d/\y i d≤(m:ℤ)+(i:ℤ)) /\
     mm ((f i:ℕ):ℤ) ((m:ℤ)+(i:ℤ)) (y i)=(w i).1:=fun i=>by
     refine ms 1 ((f i:ℕ):ℤ) ((m:ℤ)+(i:ℤ)) (w i).1 (O i-1) ?_
     have aK:=a3.2 i;have aN:(1+((O i-1:ℕ):ℤ),(m:ℤ)+(i:ℤ))=a8 i :=gY (by dsimp[a8];omega) rfl
     rw[aN];exact(w i).2
    have am:∀i:Fin l,(i:ℤ)≤((f i:ℕ):ℤ)/\((f i:ℕ):ℤ)≤(m:ℤ)+(i:ℤ) :=fun i=>by
      have cw:((f i:ℕ):ℤ)≤(m:ℤ)+(i:ℤ):=by
       have hp:((f i:ℕ):ℤ)+((w i).1.count true:ℤ)=(m:ℤ)+(i:ℤ) :=(w i).2.2
       have hnn:(0:ℤ)≤((w i).1.count true:ℤ):=hE _;linarith
      have bU:∀k:ℕ,(hk:k < l)->(k:ℤ)≤((f ⟨k,hk⟩:ℕ):ℤ):=by
       intro k;induction k with
       | zero=>intro _;omega
       | succ k ih =>
        intro hk;have h1:=ih (g9 hk);have h2:(f ⟨k,g9 hk⟩).1<(f ⟨k+1,hk⟩).1 :=t.1.2 (jc (hC k))
        omega
      exact⟨bU i.1 i.2,cw⟩
    have aR:=(aj f y (fun i=>(a6 i).1) (fun i=>(a6 i).2.1) am).mp ⟨t.1.2,fun L o al=>by
      rw[(a6 L).2.2,(a6 o).2.2];exact t.2.2 L o al⟩
    let val:∀(i:Fin l) (j:ℕ),i.1≤j->j < i.1+O i->ℕ :=fun i j h1 h2 =>
      if bD:j=i.1 then m-((f i).1-i.1)
      else m-(y i ⟨j-i.1-1,by omega⟩-(i:ℤ)).toNat
    ⟨fun i j =>if hi:i < l then
      if hj:i≤j/\j < i+O ⟨i,hi⟩ then val ⟨i,hi⟩ j hj.1 hj.2 else 0
     else 0,
     ⟨fun i j d4=>by
      by_cases hi:i < l
      · have d0:¬(i≤j/\j < i+O ⟨i,hi⟩):=fun hj=>d4 ⟨hi,hj⟩;simp[hi,d0]
      · simp[hi],
      fun i j ⟨hi,h1,h2⟩=>by
       dsimp only;rw[dif_pos hi,dif_pos ⟨h1,h2⟩];dsimp only[val];split_ifs<;>omega,
      fun i a0 Z h1 cE h2=>by
       have cd:i.1≤a0/\a0 < i.1+O i:=⟨h1,gC cE h2⟩;have cc:i.1≤Z/\Z < i.1+O i:=⟨gA h1 cE,h2⟩
       dsimp only;rw[dif_pos i.2,dif_pos cc,dif_pos i.2,dif_pos cd]
       simp only[Fin.eta];dsimp only[val];have dh:=am i;by_cases ci:a0=i.1
       · by_cases bF:Z=i.1
         · simp[ci,bF]
         · rw[dif_pos ci,dif_neg bF];have bd:=(a6 i).2.1 ⟨Z-i.1-1,by omega⟩;omega
       · have bF:Z≠i.1:=(by omega);rw[dif_neg ci,dif_neg bF]
         have hm:=(a6 i).1 (show (⟨a0-i.1-1,by omega⟩:Fin (O i-1))≤⟨Z-i.1-1,by omega⟩ from
          jd (by omega))
         have aZ:=(a6 i).2.1 ⟨a0-i.1-1,by omega⟩;have bd:=(a6 i).2.1 ⟨Z-i.1-1,by omega⟩;omega,
      fun L o j aL ck cj cD cB=>by
       have aA:∀(r:ℕ) (hr:r+1 < l),let a5:Fin l:=⟨r,g9 hr⟩
        let a7:Fin l:=⟨r+1,hr⟩
        (cR:r≤j)->(cQ:j < r+O a5) ->(cO:r+1≤j)->(cN:j < r+1+O a7) ->
        val a7 j cO cN≤val a5 j cR cQ:=by
        intro r hr a5 a7 cR cQ cO cN;have hlr:O a7 < O a5:=a3.1 (jc (hC r))
        have ha:=aR a5 hr (j-(r+1)) (by change j-(r+1) < O a7;omega);have bM:j≠r:=by omega
        have bt:=am a5;have b6:=am a7;have aZ:=(a6 a5).2.1 ⟨j-r-1,by omega⟩;dsimp only[val,a5,a7]
        rw[dif_neg bM];by_cases bE:j=r+1
        · have an:j-(r+1)=0:=(by omega);simp only[an,↓reduceDIte] at ha;rw[dif_pos bE]
          have c3:(⟨j-r-1,by omega⟩:Fin (O a5-1))=⟨0,by omega⟩ :=gI (by omega);rw[c3] at aZ ⊢
          have dw:(r:ℤ)≤y a5 ⟨0,by omega⟩:=gA bt.1 aZ.1;have h1u:y a5 ⟨0,by omega⟩≤(m:ℤ)+(r:ℤ):=aZ.2
          have dv:((r+1:ℕ):ℤ)≤((f a7:ℕ):ℤ):=b6.1;have h2u:((f a7:ℕ):ℤ)≤(m:ℤ)+((r+1:ℕ):ℤ):=b6.2
          have ds:y a5 ⟨0,by omega⟩<((f a7:ℕ):ℤ):=ha
          have aJ:(y a5 ⟨0,by omega⟩-(r:ℤ)).toNat≤(f a7).1-(r+1):=by omega
          exact Nat.sub_le_sub_left aJ m
        · have an:j-(r+1)≠0:=(by omega);simp only[an,↓reduceDIte] at ha;rw[dif_neg bE]
          have bd:=(a6 a7).2.1 ⟨j-(r+1)-1,by omega⟩
          have bl:(⟨j-r-1,by omega⟩:Fin (O a5-1)) =⟨j-(r+1),by omega⟩:=gI (by dsimp only;omega)
          rw[bl] at aZ ⊢;have dw:(r:ℤ)≤y a5 ⟨j-(r+1),by omega⟩:=gA bt.1 aZ.1
          have dv:((r+1:ℕ):ℤ)≤y a7 ⟨j-(r+1)-1,by omega⟩ :=gA b6.1 bd.1
          have ds:y a5 ⟨j-(r+1),by omega⟩ < y a7 ⟨j-(r+1)-1,by omega⟩:=ha
          have aJ:(y a5 ⟨j-(r+1),by omega⟩-(r:ℤ)).toNat ≤
           (y a7 ⟨j-(r+1)-1,by omega⟩-((r+1:ℕ):ℤ)).toNat:=by omega
          exact Nat.sub_le_sub_left aJ m
       dsimp only;rw[dif_pos o.2,dif_pos ⟨cD,cB⟩,dif_pos L.2,dif_pos ⟨ck,cj⟩];simp only[Fin.eta]
       rcases eq_or_lt_of_le aL with rfl|al
       · exact ip _
       · have dq:∀(s:ℕ) (hs:L.1+s < l) (ga:L.1+s≤j) (gb:j < L.1+s+O ⟨L.1+s,hs⟩),
          val ⟨L.1+s,hs⟩ j ga gb≤val L j ck cj:=by
          intro s;induction s with
          | zero =>
           intro hs ga gb
           have cb:∀(k:Fin l) (hk:k=L) (pa:k.1≤j) (pb:j < k.1+O k),val k j pa pb=val L j ck cj:=by
            rintro _ rfl _ _;rfl
           exact le_of_eq (cb ⟨L.1+0,hs⟩ (gI (Nat.add_zero _)) ga gb)
          | succ s ih =>
           intro hs ga gb;have bb:L.1+s < l:=g9 hs
           have ct:O ⟨L.1+(s+1),hs⟩ < O ⟨L.1+s,bb⟩ :=a3.1 (jc (hC _));have cM:L.1+s≤j:=by omega
           have cF:j < L.1+s+O ⟨L.1+s,bb⟩:=by omega
           exact gA (aA (L.1+s) hs cM cF ga gb) (ih bb cM cF)
         have bT:L.1 < o.1:=al;let s:=o.1-L.1;have bh:L.1+s=o.1:=by omega
         have aF:(⟨L.1+s,bh▸o.2⟩:Fin l)=o:=gI bh;have bo:L.1+s≤j:=by omega
         have bn:j < L.1+s+O ⟨L.1+s,bh▸o.2⟩:=(by rw[aF];omega);have hr:=dq s (bh▸o.2) bo bn
         have cb:∀(k:Fin l) (hk:k=o) (pa:k.1≤j) (pb:j < k.1+O k),val k j pa pb=val o j cD cB:=by
          rintro _ rfl _ _;rfl
         rwa[cb ⟨L.1+s,bh▸o.2⟩ aF bo bn] at hr⟩⟩
   left_inv:=fun x=>by
    apply gX;funext i j
    by_cases hi:i < l
    · by_cases hj:i≤j/\j < i+O ⟨i,hi⟩
      · dsimp only;rw[dif_pos hi,dif_pos hj];by_cases bD:j=i
        · subst bD;rw[dif_pos rfl];have cf:=x.2.2.1 j j ⟨hi,ip _,hj.2⟩;omega
        · rw[dif_neg bD]
          have cq:=mr (((m-x.1 i i+i:ℕ):ℤ)) ((m:ℤ)+(i:ℤ)) (fun d:Fin (O ⟨i,hi⟩-1) =>
            ((m-x.1 i (i+1+d.1):ℕ):ℤ)+(i:ℤ))
           (fun a b aS=>by
            have b9:a.1≤b.1:=aS;have:=a.2;have:=b.2
            have hr:x.1 i (i+1+b.1)≤x.1 i (i+1+a.1) :=
             x.2.2.2.1 ⟨i,hi⟩ (i+1+a.1) (i+1+b.1) (by dsimp only;omega) (by omega) (by
              dsimp only;omega)
            have h1:=x.2.2.1 i (i+1+a.1) ⟨hi,by omega,by omega⟩
            have h2:=x.2.2.1 i (i+1+b.1) ⟨hi,by omega,by omega⟩
            change ((m-x.1 i (i+1+a.1):ℕ):ℤ)+(i:ℤ) ≤((m-x.1 i (i+1+b.1):ℕ):ℤ)+(i:ℤ);omega)
           (fun d=>by
            have:=d.2
            have hr:x.1 i (i+1+d.1)≤x.1 i i :=
             x.2.2.2.1 ⟨i,hi⟩ i (i+1+d.1) (ip _) (by omega) (by dsimp only;omega)
            have h1:=x.2.2.1 i i ⟨hi,ip _,by omega⟩
            have h2:=x.2.2.1 i (i+1+d.1) ⟨hi,by omega,by omega⟩
            omega)
           ⟨j-i-1,by omega⟩
          dsimp only at cq;rw[cq];have bX:i+1+(j-i-1)=j:=(by omega);rw[bX]
          have cf:=x.2.2.1 i j ⟨hi,hj.1,hj.2⟩
          have:(((m-x.1 i j:ℕ):ℤ)+(i:ℤ)-(i:ℤ)).toNat=m-x.1 i j:=(by omega);rw[this];omega
      · dsimp only;rw[dif_pos hi,dif_neg hj];exact(x.2.1 i j (fun⟨_,h⟩=>hj h)).symm
    · dsimp only;rw[dif_neg hi];exact(x.2.1 i j (fun⟨h,_⟩=>hi h)).symm
   right_inv:=fun t=>by
    have aq:∀i:Fin l,i.1≤(t.1.1 i).1 /\(t.1.1 i).1≤m+i.1:=fun i=>by
     have cw:((t.1.1 i:ℕ):ℤ)≤(m:ℤ)+(i:ℤ):=by have:=(t.2.1 i).2.2;dsimp[a4,a8] at this;omega
     have bU:∀k:ℕ,(hk:k < l)->k≤(t.1.1 ⟨k,hk⟩).1:=by
      intro k;induction k with
      | zero=>intro _;exact iw _
      | succ k ih =>
       intro hk;have h1:=ih (g9 hk)
       have h2:(t.1.1 ⟨k,g9 hk⟩).1<(t.1.1 ⟨k+1,hk⟩).1 :=t.1.2 (jc (hC k));omega
     exact⟨bU i.1 i.2,by omega⟩
    have br:(⟨fun i:Fin l=>⟨m-(m-((t.1.1 i).1-i.1))+i.1,by have:=i.2;omega⟩,by
      intro a b aS;have ha:=aq a;have hb:=aq b;have al:(t.1.1 a).1<(t.1.1 b).1:=t.1.2 aS
      exact jc (by omega)⟩ :
     { g:Fin l->Fin N//gg g })=t.1:=by
     apply gX;funext i;apply gI
     have hi:=aq i;dsimp only;omega
    refine Sigma.ext ?_ ?_
    · convert br using 1;apply gX;funext i;apply gI;have aK:=a3.2 i;dsimp only
      rw[dif_pos i.2,dif_pos ⟨ip i.1,by simp only[Fin.eta];omega⟩,dif_pos rfl]
    · have c7:∀(aV aU : { g:Fin l->Fin N//gg g }) (h:aV=aU)
       (bA : { w:∀j:Fin l,lZ (a4 (aV.1 j)) (a8 j) // ∀a0 Z:Fin l,a0 < Z ->
         mc (a4 (aV.1 a0)) (a4 (aV.1 Z)) (w a0).1 (w Z).1 })
       (bz : { w:∀j:Fin l,lZ (a4 (aU.1 j)) (a8 j) // ∀a0 Z:Fin l,a0 < Z ->
         mc (a4 (aU.1 a0)) (a4 (aU.1 Z)) (w a0).1 (w Z).1 }),
       h▸bA=bz->HEq bA bz:=by rintro _ _ rfl _ _ hb;exact heq_of_eq hb
      refine c7 _ t.1 ?_ _ t.2 ?_
      · convert br using 1;apply gX;funext i;apply gI;have aK:=a3.2 i;dsimp only
        rw[dif_pos i.2,dif_pos ⟨ip i.1,by simp only[Fin.eta];omega⟩,dif_pos rfl]
      · apply gX;funext i;apply gX
        have bI:∀(ap aT : { g:Fin l->Fin N//gg g }) (hf:ap=aT)
         (u : { w:∀j:Fin l,lZ (a4 (ap.1 j)) (a8 j) // ∀a0 Z:Fin l,a0 < Z ->
           mc (a4 (ap.1 a0)) (a4 (ap.1 Z)) (w a0).1 (w Z).1 })
         (j:Fin l),((hf▸u).1 j).1=(u.1 j).1:=by
         intro _ _ rfl _ _;rfl
        rw[bI];have aK:=a3.2 i;have cv:=aq i
        have aN:(1+((O i-1:ℕ):ℤ),(m:ℤ)+(i:ℤ))=a8 i :=gY (by dsimp[a8];omega) rfl
        obtain⟨_,cf,bv⟩:=ms 1 ((t.1.1 i:ℕ):ℤ)
         ((m:ℤ)+(i:ℤ)) (t.2.1 i).1 (O i-1) (by rw[aN];exact(t.2.1 i).2)
        rw[<-bv];have b5:(((m-(if hi:i.1 < l then
         if hj:i.1 ≤ i.1 /\i.1 < i.1+O ⟨i.1,hi⟩ then
          if bD:i.1=i.1 then m-((t.1.1 ⟨i.1,hi⟩).1-i.1)
          else m-(mq ((t.1.1 ⟨i.1,hi⟩:ℕ):ℤ) (t.2.1 ⟨i.1,hi⟩).1 (i.1-i.1-1)-(i:ℤ)).toNat
         else 0 else 0)+i.1:ℕ):ℤ))=((t.1.1 i:ℕ):ℤ):=by
         rw[dif_pos i.2,dif_pos ⟨ip _,by simp only[Fin.eta];omega⟩,dif_pos rfl]
         simp only[Fin.eta];omega
        dsimp only;convert rfl using 2
        · exact b5.symm
        · funext d;have ca:=d.2;have hb:=cf d
          have hc:i.1 ≤ i.1+1+d.1 /\i.1+1+d.1 < i.1+O ⟨i.1,i.2⟩:=by simp only[Fin.eta];omega
          have d3:i.1+1+d.1≠i.1:=(by omega);have aJ:i.1+1+d.1-i.1-1=d.1:=by omega
          rw[dif_pos i.2,dif_pos hc,dif_neg d3];simp only[Fin.eta,aJ];omega }
private lemma nj (m a b : ℕ) (ap : b < a) (hb : 0 < b) :
 (Nat.card (mE ![a,b] m):ℤ) =(∑s∈range (m+1),((a+s).choose s:ℤ)*((b+s).choose s:ℤ)) -
  (∑s∈range m,((a+s).choose s:ℤ)*((b+s+2).choose (s+2):ℤ)):=by
 have a0:mB (![a,b]:lm->ℕ) :=⟨fun i j aw=>by fin_cases i<;>fin_cases j<;>simp[ap] at aw ⊢,
   fun i=>by fin_cases i<;>simp<;>omega⟩
 rw[ni ![a,b] m a0];have ak:∀M:Matrix (Fin (2*1)) (Fin (2*1)) ℤ,mJ M=M 0 1:=fun M=>by simp[mJ]
 rw[ak,ng,m7];let N:=m+2;let u:ℕ->ℤ:=fun s=>((a-1+s).choose s:ℤ)
 let v:ℕ->ℤ:=fun t=>((b-1+t).choose t:ℤ)
 have hu:∀k:Fin N,nf m 1 (nh ![a,b]) 0 k =if k.1≤m then u (m-k.1) else 0:=by
  intro k;have ar:nh ![a,b] 0=a:=(by simp[nh]);simp only[nf,ar,Fin.val_zero,dW,add_zero]
  by_cases Z:k.1≤m
  · rw[if_pos Z];have h1:(a:ℤ)-1+(m:ℤ)-(k:ℤ)=(((a-1)+(m-k.1):ℕ):ℤ):=by omega
    have h2:(m:ℤ)-(k:ℤ)=((m-k.1:ℕ):ℤ):=(by omega);rw[h1,h2,lG]
  · rw[if_neg Z,lE _ _ (by omega)]
 have hv:∀l:Fin N,nf m 1 (nh ![a,b]) 1 l=v (m+1-l.1):=by
  intro l;have aq:nh ![a,b] 1=b:=(by simp[nh]);simp only[nf,aq,Fin.val_one,dV]
  have hl2:l.1≤m+1:=by have:=l.2;omega
  have h1:(b:ℤ)-1+(m:ℤ)+1-(l:ℤ)=(((b-1)+(m+1-l.1):ℕ):ℤ):=by omega
  have h2:(m:ℤ)+1-(l:ℤ)=((m+1-l.1:ℕ):ℤ):=(by omega);rw[h1,h2,lG]
 simp_rw [hu,hv]
 have o:(∑k:Fin N,∑l∈univ.filter (fun l:Fin N=>k < l),
  ((if k.1≤m then u (m-k.1) else 0)*v (m+1-l.1) - (if l.1≤m then u (m-l.1) else 0)*v (m+1-k.1))) =
  ∑k∈range (m+1),(u (m-k)*(∑l∈Ico (k+1) (m+2),v (m+1-l)) - v (m+1-k)*(∑l∈Ico (k+1) (m+1),u
   (m-l))):=by
  refine(Fin.sum_univ_eq_sum_range (fun k=>∑l∈univ.filter (fun l:Fin N=>k < l.1),
    ((if k≤m then u (m-k) else 0)*v (m+1-l.1) -
     (if l.1≤m then u (m-l.1) else 0)*v (m+1-k))) N).trans ?_
  change (∑k∈range (m+1+1),_)= _;rw[dH]
  have a7:(∑l∈univ.filter (fun l:Fin N=>m+1 < l.1),((if m+1≤m then u (m-(m+1)) else 0)*v (m+1-l.1) -
    (if l.1≤m then u (m-l.1) else 0)*v (m+1-(m+1))))=0 :=
   sum_eq_zero fun l O=>jf (iJ O).2 (by have:=l.2;omega)
  rw[a7,eu];refine gF rfl fun k hk=> ?_
  have Z:k≤m:=Nat.lt_succ_iff.mp (je hk);rw[if_pos Z,fv,<-fr];congr 1
  · congr 1;refine jm (fun l _ =>l.1) ?_ ?_ ?_ (fun _ _ =>rfl)
    · intro l O;have:=(iJ O).2;have:=l.2;exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a _ b _ h;exact gI h
    · intro x hx;have:=mem_Ico.mp hx
      exact⟨⟨x,by change x < m+2;omega⟩,iK ⟨gj _,by change k < x;omega⟩,rfl⟩
  · rw[fr]
    have a5:(∑l∈univ.filter (fun l:Fin N=>k < l.1),(if l.1≤m then u (m-l.1) else 0)*v (m+1-k)) =
     ∑l∈univ.filter (fun l:Fin N=>k < l.1 /\l.1≤m),v (m+1-k)*u (m-l.1):=by
     rw[<-k6 (univ.filter fun l:Fin N=>k < l.1) (fun l:Fin N=>l.1≤m)]
     have hz:(∑l∈(univ.filter fun l:Fin N=>k < l.1).filter (fun l=>¬l.1≤m),
      (if l.1≤m then u (m-l.1) else 0)*v (m+1-k))=0 :=
      sum_eq_zero fun l O=>by simp[(iJ O).2]
     rw[hz,eu,filter_filter];refine gF rfl fun l O=>by simp[(iJ O).2.2,eG]
    rw[a5];refine jm (fun l _ =>l.1) ?_ ?_ ?_ (fun _ _ =>rfl)
    · intro l O;have:=(iJ O).2;exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a _ b _ h;exact gI h
    · intro x hx;have:=mem_Ico.mp hx
      exact⟨⟨x,by change x < m+2;omega⟩,iK ⟨gj _,by change k < x;omega,by change x≤m;omega⟩,rfl⟩
 rw[o]
 have L:∀(x r:ℕ),(∑t∈range (r+1),((x+t).choose t:ℤ)) =((x+1+r).choose r:ℤ):=by
  intro x r
  induction r with
  | zero=>simp
  | succ r ih =>
   rw[dH,ih];have:x+1+(r+1)=(x+1+r)+1:=(by omega);rw[this,Nat.choose_succ_succ']
   have:x+1+r=x+(r+1):=(by omega);rw[this];push_cast;ring
 have aD:∀k≤m,(∑l∈Ico (k+1) (m+2),v (m+1-l)) =((b+(m-k)).choose (m-k):ℤ):=by
  intro k Z
  have a6:(∑l∈Ico (k+1) (m+2),v (m+1-l)) =∑t∈range (m-k+1),((b-1+t).choose t:ℤ):=by
   refine jm (fun l _ =>m+1-l) ?_ ?_ ?_ (fun _ _ =>rfl)
   · intro l O;have:=mem_Ico.mp O;exact gQ (by omega)
   · intro ai h1 ah h2 al;have:=mem_Ico.mp h1;have:=mem_Ico.mp h2;omega
   · intro t ht;have:=je ht;exact⟨m+1-t,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw[a6,L (b-1) (m-k)];congr 2;omega
 have aF:∀k≤m,(∑l∈Ico (k+1) (m+1),u (m-l)) =if k < m then ((a+(m-1-k)).choose (m-1-k):ℤ) else 0:=by
  intro k Z;by_cases av:k < m
  · rw[if_pos av]
    have a6:(∑l∈Ico (k+1) (m+1),u (m-l)) =∑t∈range (m-1-k+1),((a-1+t).choose t:ℤ):=by
     refine jm (fun l _ =>m-l) ?_ ?_ ?_ (fun _ _ =>rfl)
     · intro l O;have:=mem_Ico.mp O;exact gQ (by omega)
     · intro ai h1 ah h2 al;have:=mem_Ico.mp h1;have:=mem_Ico.mp h2;omega
     · intro t ht;have:=je ht;exact⟨m-t,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    rw[a6,L (a-1) (m-1-k)];congr 2;omega
  · have al:k=m:=(by omega);subst al;simp
 have aj:(∑k∈range (m+1),(u (m-k)*(∑l∈Ico (k+1) (m+2),v (m+1-l)) -
   v (m+1-k)*(∑l∈Ico (k+1) (m+1),u (m-l)))) =
  (∑s∈range (m+1),u s*((b+s).choose s:ℤ)) - (∑s∈range m,((a+s).choose s:ℤ)*v (s+2)):=by
  rw[fv];congr 1
  · refine(gF rfl fun k hk=>by rw[aD k (by have:=je hk;omega)]).trans ?_
    simpa using sum_range_reflect (fun s=>u s*((b+s).choose s:ℤ)) (m+1)
  · refine(gF rfl fun k hk=>by rw[aF k (by have:=je hk;omega)]).trans ?_
    rw[dH];simp only[lt_self_iff_false,↓reduceIte,mul_zero,add_zero]
    refine(gF rfl fun k hk=>by rw[if_pos (je hk),eG]).trans ?_
    rw[<-sum_range_reflect (fun s=>((a+s).choose s:ℤ)*v (s+2)) m];refine gF rfl fun k hk=> ?_
    have:=je hk;rw[show m-1-k+2=m+1-k by omega]
 rw[aj]
 have a4:(∑s∈range (m+1),u s*((b+s).choose s:ℤ)) =(∑s∈range (m+1),((a+s).choose s:ℤ)*((b+s).choose
  s:ℤ)) -
  (∑s∈range m,((a+s).choose s:ℤ)*((b+s+1).choose (s+1):ℤ)):=by
  induction m with
  | zero=>simp[u]
  | succ m _ =>
   clear * - ap hb
   have h1:∀s:ℕ,u (s+1)=((a+s+1).choose (s+1):ℤ)-((a+s).choose s:ℤ):=by
    intro s;have an:=Nat.choose_succ_succ (a+s) s;have am:a-1+(s+1)=a+s:=by omega
    dsimp only[u];rw[am,an];push_cast;ring
   rw[sum_range_succ' _ (m+1),sum_range_succ' _ (m+1)];simp only[u,dZ,dV,mul_one]
   have a8:(∑k∈range (m+1),((a-1+(k+1)).choose (k+1):ℤ)*((b+(k+1)).choose (k+1):ℤ)) =(∑k∈range
    (m+1),
     ((a+(k+1)).choose (k+1):ℤ)*((b+(k+1)).choose (k+1):ℤ)) -
    (∑k∈range (m+1),((a+k).choose k:ℤ)*((b+k+1).choose (k+1):ℤ)):=by
    rw[<-fv];refine gF rfl fun k _ => ?_
    have ao:=h1 k;dsimp[u] at ao;have aB:a+(k+1)=a+k+1:=(by omega);have aA:b+(k+1)=b+k+1:=by omega
    rw[aB,aA,ao];ring
   rw[a8];ring
 have a3:(∑s∈range m,((a+s).choose s:ℤ)*v (s+2)) =
  (∑s∈range m,((a+s).choose s:ℤ)*((b+s+2).choose (s+2):ℤ)) -
  (∑s∈range m,((a+s).choose s:ℤ)*((b+s+1).choose (s+1):ℤ)):=by
  rw[<-fv];refine gF rfl fun s _ => ?_
  have an:=Nat.choose_succ_succ (b+s+1) (s+1);have am:b-1+(s+2)=b+s+1:=by omega
  dsimp only[v];rw[am,an];push_cast;ring
 rw[a4,a3];ring
private def nk {t : ℕ} (a b : ℕ) (h : Fin t → ℕ) : Fin (t+2)->ℕ :=Fin.cases a (Fin.cases b h)
private lemma nl {t a b : ℕ} {O : Fin t → ℕ} (L : mB O) (Z : b < a) (hb : 0 < b)
 (a0 : ∀ i : Fin t, O i < b) : mB (nk a b O):=by
 refine⟨fun i j=> ?_,fun i=> ?_⟩
 · refine Fin.cases ?_ (fun i'=> ?_) i<;>refine Fin.cases ?_ (fun j'=> ?_) j
   · intro o;exact jf o (lt_irrefl _)
   · intro _;exact Fin.cases Z (fun k=>lt_trans (a0 k) Z) j'
   · intro o;exact jf o (not_lt_of_gt (Fin.succ_pos _))
   · intro o;have h:i' < j':=Fin.succ_lt_succ_iff.mp o
     revert h
     refine Fin.cases ?_ (fun u=> ?_) i'<;>refine Fin.cases ?_ (fun v=> ?_) j'
     · intro h;exact jf h (lt_irrefl _)
     · intro _;exact a0 v
     · intro h;exact jf h (not_lt_of_gt (Fin.succ_pos _))
     · intro h;exact L.1 (Fin.succ_lt_succ_iff.mp h)
 · refine Fin.cases (lt_trans hb Z) (Fin.cases hb L.2) i
private def nm {t : ℕ} (m : ℕ) (o : Fin t → ℕ) :
 Matrix (Fin (m+2)) (Fin (m+2)) ℚ :=
 let s:ℕ:=(t+1)/2;let N:ℕ:=m+2+2*s;let J:Matrix (Fin N) (Fin N) ℚ:=m2 ℚ N
 let Htau:Matrix (Fin (2*s)) (Fin N) ℚ:=(nf (m+2) s (nh o)).map Int.cast
 let A:Matrix (Fin (2*s)) (Fin (2*s)) ℚ:=Htau*J*ad Htau;let h:Fin (m+2)->Fin N:=fun k=>⟨k.1,by
  omega⟩
 let W:Matrix (Fin (m+2)) (Fin (2*s)) ℚ:=fun k i=>(J*ad Htau) (h k) i
 fun k l=>mJ ((f4 !![0,J (h k) (h l);-J (h k) (h l),0]
  (of ![W k,W l]) (-(of ![W k,W l]).transpose) A).reindex
  (m8 1 s) (m8 1 s))
private lemma nn {t : ℕ} (m : ℕ) (a5 : Fin t → ℕ) :
 mK (nm m a5):=by
 set s:ℕ:=(t+1)/2;set N:ℕ:=m+2+2*s;let J:Matrix (Fin N) (Fin N) ℚ:=m2 ℚ N
 let Htau:Matrix (Fin (2*s)) (Fin N) ℚ:=(nf (m+2) s (nh a5)).map Int.cast
 let A:Matrix (Fin (2*s)) (Fin (2*s)) ℚ:=Htau*J*ad Htau
 have hA:mK A:=by
  refine⟨fun i j=> ?_,fun i=> ?_⟩
  · dsimp only[A];rw[m7,m7,<-k9];exact gF rfl fun k _ =>by rw[<-k9];exact gF rfl fun l _ =>by ring
  · dsimp only[A];rw[m7];exact sum_eq_zero fun k _ =>sum_eq_zero fun l _ =>by ring
 let L:Fin (m+2)->Fin N:=fun k=>⟨k.1,by omega⟩
 let W:Matrix (Fin (m+2)) (Fin (2*s)) ℚ:=fun k i=>(J*ad Htau) (L k) i;let E:=m8 1 s
 let o:=f4 !![(0:ℚ),1;1,0] (0:Matrix lm (Fin (2*s)) ℚ)
  (0:Matrix (Fin (2*s)) lm ℚ) (1:Matrix (Fin (2*s)) (Fin (2*s)) ℚ)
 let P:=o.reindex E E
 have a3:P.det= -1:=by
  dsimp only[P];rw[det_reindex_self];dsimp only[o];rw[det_fromBlocks_zero₁₂,det_one,eo,dp];norm_num
 have Z:∀k l:Fin (m+2),nm m a5 l k= -nm m a5 k l:=by
  intro k l
  let O:=(f4 !![0,J (L k) (L l);-J (L k) (L l),0]
   (of ![W k,W l]) (-(of ![W k,W l]).transpose) A).reindex E E
  let ah:=(f4 !![0,J (L l) (L k);-J (L l) (L k),0]
   (of ![W l,W k]) (-(of ![W l,W k]).transpose) A).reindex E E
  have a4:mK O:=by
   refine⟨fun u v=> ?_,fun u=> ?_⟩
   · simp only[O,reindex_apply,submatrix_apply]
     cases E.symm u with
     | inl a=>cases E.symm v with
      | inl b=>fin_cases a<;>fin_cases b<;>simp
      | inr b=>simp
     | inr a=>cases E.symm v with
      | inl b=>simp
      | inr b=>exact hA.1 a b
   · simp only[O,reindex_apply,submatrix_apply]
     cases E.symm u with
     | inl a=>fin_cases a<;>simp
     | inr a=>simp[hA.2]
  have a0:P*O*ad P=ah:=by
   have a7:J (L l) (L k)= -J (L k) (L l):=(m3 ℚ N).1 _ _
   have a8:(ad o)=o:=by
    ext x y;cases x with
    | inl a=>cases y with
     | inl b=>fin_cases a<;>fin_cases b<;>simp[o]
     | inr b=>simp[o]
    | inr a=>cases y with
     | inl b=>simp[o]
     | inr b=>simp[o,one_apply,eq_comm]
   have a6:P*O*ad P =(o*f4 !![0,J (L k) (L l);-J (L k) (L l),0]
     (of ![W k,W l]) (-(of ![W k,W l]).transpose) A *(ad o)).reindex E E:=by
    ext u v;simp only[P,O,dm,reindex_apply,submatrix_apply,transpose_apply]
    rw[<-E.symm.sum_comp];refine gF rfl fun x _ => ?_;rw[<-E.symm.sum_comp]
   rw[a6,a8];congr 1;simp only[o,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.one_mul,au,add_zero,zero_add]
   ext x y
   cases x with
   | inl a =>
    cases y with
    | inl b=>fin_cases a<;>fin_cases b<;>simp[a7]
    | inr b=>fin_cases a<;>simp
   | inr a =>
    cases y with
    | inl b=>fin_cases b<;>simp[dm]
    | inr b=>simp
  have hc:=m1 P O a4;rw[a0,a3,cm] at hc;exact hc
 refine⟨fun k l=>by have h:=Z l k;linarith,fun k=> ?_⟩
 have h:=Z k k;linarith
private lemma np {t : ℕ} (m : ℕ) (a6 : Fin t → ℕ) (aK : mB a6)
 (a b : ℕ) (bc : b < a) (hb : 0 < b) (bb : ∀ i : Fin t, a6 i < b) :
 (Nat.card (mE (nk a b a6) m):ℚ) =∑k:Fin (m+1),∑l:Fin (m+2),(((a-1+(m-k.1)).choose (m-k.1):ℕ):ℚ) *
   (((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℚ) *nm m a6 ⟨k.1,by omega⟩ l:=by
 have aL:=nl aK bc hb bb;have aS:=gH (Int.cast (R:=ℚ)) (ni (nk a b a6) m aL)
 rw[d5,<-eq_intCast (Int.castRingHom ℚ),mO] at aS;rw[aS];set s:ℕ:=(t+1)/2
 have aD:(t+2+1)/2=1+s:=(by omega);set N:ℕ:=m+2+2*s;have aT:m+2*((t+2+1)/2)=N:=by omega
 let J:Matrix (Fin N) (Fin N) ℚ:=m2 ℚ N
 let Htau:Matrix (Fin (2*s)) (Fin N) ℚ:=(nf (m+2) s (nh a6)).map Int.cast
 let u:Fin N->ℚ:=fun k =>if k.1≤m then (((a-1+(m-k.1)).choose (m-k.1):ℕ):ℚ) else 0
 let v:Fin N->ℚ:=fun l =>if l.1≤m+1 then (((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℚ) else 0
 let ak:Matrix lm (Fin N) ℚ:=of ![u,v]
 let o:Matrix (Fin (2*(1+s))) (Fin N) ℚ :=(f4 ak (0:Matrix lm (Fin 0) ℚ) Htau 0).submatrix
   (m8 1 s).symm Sum.inl
 have aI:mJ ((ng m ((t+2+1)/2) (nh (nk a b a6))).map (Int.castRingHom ℚ))=mJ (o*J*ad o):=by
  have b5:∀(a7 al:ℕ) (h:a7=al) (aq:Matrix (Fin (2*a7)) (Fin (2*a7)) ℚ)
   (ap:Matrix (Fin (2*al)) (Fin (2*al)) ℚ),(∀i j:Fin (2*a7),aq i j=ap ⟨i.1,by omega⟩ ⟨j.1,by
    omega⟩) ->
   mJ aq=mJ ap:=by
   intro a7 _ rfl aq ap h;exact gH mJ (Matrix.ext h)
  refine b5 _ _ aD _ _ fun i j=> ?_
  have a0:∀(p:Fin (2*((t+2+1)/2))) (k:Fin N),((nf m ((t+2+1)/2) (nh (nk a b a6)) p
    ⟨k.1,by omega⟩:ℤ):ℚ)=o ⟨p.1,by omega⟩ k:=by
   intro p k;by_cases b8:p.1=0
   · have aP:p=⟨0,by omega⟩:=gI b8;rw[aP]
     have he:(m8 1 s).symm ⟨0,by omega⟩=Sum.inl 0:=by apply (m8 1 s).injective;ext;simp[m8]
     have ai:nh (nk a b a6) ⟨0,by omega⟩=a:=by simp only[nh,dif_pos (show 0 < t+2 by omega)];rfl
     simp only[o,submatrix_apply,he,Matrix.fromBlocks_apply₁₁,ak,
      of_apply,cons_val_zero,u,nf,ai,dW,add_zero]
     by_cases aF:k.1≤m
     · simp only[if_pos aF];have h1:(a:ℤ)-1+(m:ℤ)-(k:ℤ)=(((a-1)+(m-k.1):ℕ):ℤ):=by omega
       have h2:(m:ℤ)-(k:ℤ)=((m-k.1:ℕ):ℤ):=(by omega);rw[h1,h2,lG];simp
     · simp only[if_neg aF];rw[lE _ _ (by omega)];simp
   · by_cases b6:p.1=1
     · have aP:p=⟨1,by omega⟩:=gI b6;rw[aP]
       have he:(m8 1 s).symm ⟨1,by omega⟩=Sum.inl 1:=by apply (m8 1 s).injective;ext;simp[m8]
       have ai:nh (nk a b a6) ⟨1,by omega⟩=b:=by simp only[nh,dif_pos (show 1 < t+2 by omega)];rfl
       simp only[o,submatrix_apply,he,Matrix.fromBlocks_apply₁₁,ak,
        of_apply,cons_val_one,v,nf,ai,dV]
       by_cases aF:k.1≤m+1
       · have h1:(b:ℤ)-1+(m:ℤ)+1-(k:ℤ) =(((b-1)+(m+1-k.1):ℕ):ℤ):=by omega
         have h2:(m:ℤ)+1-(k:ℤ)=((m+1-k.1:ℕ):ℤ):=(by omega);rw[h1,h2,lG];simp[aF]
       · rw[lE _ _ (by omega)];simp[aF]
     · have b9:2≤p.1:=by omega
       have he:(m8 1 s).symm ⟨p.1,by omega⟩=Sum.inr ⟨p.1-2,by omega⟩:=by
        apply (m8 1 s).injective;ext;simp[m8];omega
       have ai:nh (nk a b a6) p=nh a6 ⟨p.1-2,by omega⟩:=by
        simp only[nh];by_cases aR:p.1 < t+2
        · have am:p.1-2 < t:=(by omega);rw[dif_pos aR,dif_pos am]
          obtain⟨q,hq⟩:∃q:ℕ,p.1=q+2:=⟨p.1-2,by omega⟩
          have aO:(⟨p.1,aR⟩:Fin (t+2))=(⟨q,by omega⟩:Fin t).succ.succ :=gI hq
          rw[aO];simp only[nk,Fin.cases_succ];congr 1;exact gI (by dsimp only;omega)
        · have am:¬(p.1-2 < t):=(by omega);rw[dif_neg aR,dif_neg am]
       simp only[o,submatrix_apply,he,Matrix.fromBlocks_apply₂₁,Htau,Matrix.map_apply,nf,ai]
       congr 2<;>(push_cast;omega)
  simp only[Matrix.map_apply,Int.coe_castRingHom,ng,m7,J];rw[bQ]
  refine jm (fun k _ =>(⟨k.1,by omega⟩:Fin N)) (fun _ _ =>gj _)
   (fun aY _ aX _ h=>gI (by simpa using gH Fin.val h))
   (fun k _ =>⟨⟨k.1,by omega⟩,gj _,gI rfl⟩) fun k _ => ?_
  rw[bQ];refine jm (fun l _ =>(⟨l.1,by omega⟩:Fin N)) (fun l hl=>iK ⟨gj _,jc (iJ hl).2⟩)
   (fun aW _ aV _ h=>gI (by simpa using gH Fin.val h))
   (fun l hl=>⟨⟨l.1,by omega⟩,iK ⟨gj _,jc (iJ hl).2⟩,gI rfl⟩)
   fun l _ => ?_
  push_cast;rw[a0 i ⟨k.1,by omega⟩,a0 j ⟨l.1,by omega⟩,a0 i ⟨l.1,by omega⟩,a0 j ⟨k.1,by omega⟩]
 rw[aI];let eK:Fin N->Matrix (Fin 1) (Fin N) ℚ:=fun k=>fun _ c=>if c=k then 1 else 0
 let L:Fin N->Fin N->Matrix (Fin (2*(1+s))) (Fin N) ℚ:=fun k l =>
  (f4 (of ![fun c=>if c=k then (1:ℚ) else 0,fun c=>if c=l then (1:ℚ) else 0])
   (0:Matrix lm (Fin 0) ℚ) Htau 0).submatrix (m8 1 s).symm Sum.inl
 rw[m6 o]
 have a5:∀f : { g:Fin (2*(1+s))->Fin N//gg g },(o.submatrix id f.1).det =∑k:Fin (m+1),∑l:Fin (m+2),
    (((a-1+(m-k.1)).choose (m-k.1):ℕ):ℚ) *(((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℚ) *
    ((L ⟨k.1,by omega⟩ ⟨l.1,by omega⟩).submatrix id f.1).det:=by
  intro f;have aJ:(m8 1 s).symm 0=Sum.inl 0:=by apply (m8 1 s).injective;ext;simp[m8]
  have aw:∀c:Fin N,o 0 c =∑k:Fin (m+1),(((a-1+(m-k.1)).choose (m-k.1):ℕ):ℚ) *
    (if c=⟨k.1,by omega⟩ then 1 else 0):=by
   intro c
   simp only[o,submatrix_apply,aJ,Matrix.fromBlocks_apply₁₁,ak,
    of_apply,cons_val_zero,u]
   by_cases ao:c.1≤m
   · rw[if_pos ao,io ⟨c.1,by omega⟩]
     · simp
     · intro k _ hk;rw[if_neg (fun h=>hk (gI (by simpa using gH Fin.val h.symm))),mul_zero]
     · intro h;exact jf (gj _) h
   · rw[if_neg ao];refine(sum_eq_zero fun k _ => ?_).symm
     rw[if_neg (fun h=>ao (by have hv:c.1=k.1:=gH Fin.val h;omega)),mul_zero]
  have aU:(m8 1 s).symm ⟨1,by omega⟩=Sum.inl 1:=by apply (m8 1 s).injective;ext;simp[m8]
  have av:∀c:Fin N,o ⟨1,by omega⟩ c =∑l:Fin (m+2),(((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℚ) *
    (if c=⟨l.1,by omega⟩ then 1 else 0):=by
   intro c
   have ar:o ⟨1,by omega⟩ c=v c:=by
    simp only[o,submatrix_apply,aU,Matrix.fromBlocks_apply₁₁,ak,
     of_apply,cons_val_one];rfl
   rw[ar];dsimp only[v];by_cases ao:c.1≤m+1
   · rw[if_pos ao,io ⟨c.1,by omega⟩]
     · simp
     · intro l _ hl;rw[if_neg (fun h=>hl (gI (by simpa using gH Fin.val h.symm))),mul_zero]
     · intro h;exact jf (gj _) h
   · rw[if_neg ao];refine(sum_eq_zero fun l _ => ?_).symm
     rw[if_neg (fun h=>ao (by have hv:c.1=l.1:=gH Fin.val h;omega)),mul_zero]
  let O:Fin (2*s+2)≃Fin (2*(1+s)):=finCongr (by omega)
  have aj:∀M:Matrix (Fin (2*(1+s))) (Fin N) ℚ,
   (∀r:Fin (2*s),∀c,M (O r.succ.succ) c=o (O r.succ.succ) c) ->(M.submatrix id f.1).det =
    ∑a3:Fin (2*s+2),∑Z:Fin (2*s+1),(-1:ℚ)^(a3.1+Z.1)*M 0 (f.1 (O a3)) *
      M ⟨1,by omega⟩ (f.1 (O (a3.succAbove Z))) *(o.submatrix (O∘fY∘fY)
       (f.1∘O∘a3.succAbove∘Z.succAbove)).det:=by
   intro M hM;rw[<-det_reindex_self O.symm (M.submatrix id f.1),j4]
   refine gF rfl fun a3 _ => ?_
   rw[j4,fr];refine gF rfl fun Z _ => ?_
   have aZ:(((M.submatrix id f.1).reindex O.symm O.symm).submatrix
    fY a3.succAbove).submatrix fY Z.succAbove =
    o.submatrix (O∘fY∘fY) (f.1∘O∘a3.succAbove∘Z.succAbove):=by
    ext r c;exact hM r _
   rw[aZ];have ba:O 0=0:=rfl;have b4:O (0:Fin (2*s+1)).succ=⟨1,by omega⟩:=rfl
   simp only[reindex_apply,Equiv.symm_symm,submatrix_apply,id_eq,ba,b4,pow_add];ring
  rw[aj o (fun _ _ =>rfl)]
  have a8:∀k l (r:Fin (2*s)) c,L k l (O r.succ.succ) c=o (O r.succ.succ) c:=by
   intro k l r c
   have he:(m8 1 s).symm (O r.succ.succ)=Sum.inr r:=by apply (m8 1 s).injective;ext;simp[m8,O];omega
   simp[L,o,he]
  have aN:∀k l c,L k l 0 c=if c=k then 1 else 0:=by intro k l c;simp[L,aJ]
  have aM:∀k l c,L k l ⟨1,by omega⟩ c=if c=l then 1 else 0:=by intro k l c;simp[L,aU]
  simp_rw [aj _ (a8 _ _),aN,aM,aw,av]
  trans (∑a3:Fin (2*s+2),∑Z:Fin (2*s+1),∑k:Fin (m+1),∑l:Fin (m+2),
    (((a-1+(m-k.1)).choose (m-k.1):ℕ):ℚ) *(((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℚ) *
    ((-1:ℚ)^(a3.1+Z.1) *(if f.1 (O a3)=⟨k.1,by omega⟩ then (1:ℚ) else 0) *
     (if f.1 (O (a3.succAbove Z))=⟨l.1,by omega⟩ then (1:ℚ) else 0) *(o.submatrix (O∘fY∘fY)
      (f.1∘O∘a3.succAbove∘Z.succAbove)).det))
  · refine gF rfl fun a3 _ =>gF rfl fun Z _ => ?_
    simp_rw [mul_sum,sum_mul]
    rw[ft];refine gF rfl fun k _ =>gF rfl fun l _ =>by ring
  · rw[ft]
    conv_lhs=>arg 2;ext Z;rw[ft]
    rw[ft];refine gF rfl fun k _ => ?_;rw[ft]
    conv_lhs=>arg 2;ext Z;rw[ft]
    rw[ft];refine gF rfl fun l _ => ?_
    simp_rw [mul_sum]
 simp_rw [a5]
 rw[ft];refine gF rfl fun k _ => ?_;rw[ft];refine gF rfl fun l _ => ?_
 rw[<-fr,<-m6];congr 2;ext u w;let E:=m8 1 s;let k':Fin N:=⟨k.1,by omega⟩
 let l':Fin N:=⟨l.1,by omega⟩;have a4:=m3 ℚ N
 have ah:∀z c,L k' l' z c =match E.symm z with
  | Sum.inl 0=>if c=k' then 1 else 0
  | Sum.inl 1=>if c=l' then 1 else 0
  | Sum.inr r=>Htau r c:=by
  intro z c;dsimp only[L,submatrix_apply]
  cases E.symm z with
  | inl a=>fin_cases a<;>rfl
  | inr r=>rfl
 have an:(L k' l'*J*(L k' l').transpose) u w =∑x:Fin N,(∑y:Fin N,L k' l' u y*J y x)*L k' l' w x:=by
  simp only[dm,transpose_apply]
 rw[an];simp only[ah u,ah w]
 change _ =(f4 !![0,J k' l';-J k' l',0] (of ![fun i=>(J*ad Htau) k' i,fun i=>(J*ad Htau) l' i])
  (-(of ![fun i=>(J*ad Htau) k' i,fun i=>(J*ad Htau) l' i]).transpose)
  (Htau*J*ad Htau)) (E.symm u) (E.symm w)
 cases E.symm u with
 | inl a =>
  cases E.symm w with
  | inl b =>
   fin_cases a<;>fin_cases b
   · simpa using a4.2 k'
   · simp
   · simpa using a4.1 l' k'
   · simpa using a4.2 l'
  | inr b =>fin_cases a<;>simp[dm]
 | inr a =>
  cases E.symm w with
  | inl b =>
   fin_cases b
   · simp only[mul_ite,mul_one,mul_zero,sum_ite_eq',gj,↓reduceIte]
     have aB:(-(of ![fun i=>(J*ad Htau) k' i,fun i=>(J*ad Htau) l' i]).transpose) a 0 =
      -∑y:Fin N,J k' y*Htau a y:=by
      simp[dm]
     refine Eq.trans ?_ aB.symm
     rw[<-k9];exact gF rfl fun y _ =>by dsimp only[J];rw[a4.1 y k'];ring
   · simp only[mul_ite,mul_one,mul_zero,sum_ite_eq',gj,↓reduceIte]
     have aA:(-(of ![fun i=>(J*ad Htau) k' i,fun i=>(J*ad Htau) l' i]).transpose) a 1 =
      -∑y:Fin N,J l' y*Htau a y:=by
      simp[dm]
     refine Eq.trans ?_ aA.symm
     rw[<-k9];exact gF rfl fun y _ =>by dsimp only[J];rw[a4.1 y l'];ring
  | inr b =>simp[dm]
private lemma nq {t : ℕ} (m q : ℕ) (hq : 1 ≤ q) (b6 : 2 * q ≤ m + 2) (a0 : Fin t → ℕ) (ap : mB a0) :
 let ao:Fin (2*q)->Fin (m+2):=fun i=>⟨i.1,by omega⟩
 mJ ((nm m a0).submatrix ao ao) =((Nat.card (mE a0 (m+2)):ℚ))^(q-1) *
   (Nat.card (mE a0 (m+2-2*q)):ℚ):=by
 intro ao;set s:ℕ:=(t+1)/2;set N:ℕ:=m+2+2*s;let J:Matrix (Fin N) (Fin N) ℚ:=m2 ℚ N
 let Htau:Matrix (Fin (2*s)) (Fin N) ℚ:=(nf (m+2) s (nh a0)).map Int.cast
 let A:Matrix (Fin (2*s)) (Fin (2*s)) ℚ:=Htau*J*ad Htau
 have an:mK A:=by
  refine⟨fun i j=> ?_,fun i=> ?_⟩
  · dsimp only[A];rw[m7,m7,<-k9];exact gF rfl fun _ _ =>by rw[<-k9];exact gF rfl fun _ _ =>by ring
  · dsimp only[A];rw[m7];exact sum_eq_zero fun _ _ =>sum_eq_zero fun _ _ =>by ring
 have aw:mJ A=(Nat.card (mE a0 (m+2)):ℚ):=by
  have h:=gH (Int.cast (R:=ℚ)) (ni a0 (m+2) ap);rw[d5,<-eq_intCast (Int.castRingHom ℚ),mO] at h
  rw[h];congr 1;ext i j;dsimp only[A,J];rw[m7]
  simp only[Matrix.map_apply,Int.coe_castRingHom,ng,m7,bQ,Int.cast_sub,bP];rfl
 have a8:mJ A≠0:=by rw[aw];exact gn (iG (mG a0 (m+2)))
 let o:Fin (2*q)->Fin N:=fun i=>⟨i.1,by omega⟩;let Z:Matrix (Fin (2*q)) (Fin (2*q)) ℚ:=J.submatrix
  o o
 have am:mK Z:=mL (m3 ℚ N) o;let W:Matrix (Fin (2*q)) (Fin (2*s)) ℚ:=fun i j=>(J*ad Htau) (o i) j
 have a4:=nd hq A an a8 Z am W;dsimp only at a4
 have a7:(nm m a0).submatrix ao ao=fun a b:Fin (2*q) =>mJ ((f4 !![0,Z a b;-Z a b,0]
   (of ![W a,W b]) (-(of ![W a,W b]).transpose) A).reindex
   (m8 1 s) (m8 1 s)):=rfl
 rw[a7,a4,aw];congr 1;let aV:Matrix (Fin (2*q)) (Fin N) ℚ:=fun i c=>if c=o i then 1 else 0
 let L:Matrix (Fin (2*(q+s))) (Fin N) ℚ :=(f4 aV (0:Matrix (Fin (2*q)) (Fin 0) ℚ) Htau 0).submatrix
   (m8 q s).symm Sum.inl
 have ah:(f4 Z W (-ad W) A).reindex (m8 q s) (m8 q s)=L*J*ad L:=by
  let E:=m8 q s;have aJ:=m3 ℚ N;ext u v;have hH:∀z c,L z c=match E.symm z with
   | Sum.inl a=>if c=o a then 1 else 0
   | Sum.inr a=>Htau a c:=by
   intro z c;dsimp only[L,submatrix_apply,E]
   cases (m8 q s).symm z<;>rfl
  simp only[reindex_apply,submatrix_apply,dm,transpose_apply,hH u,hH v]
  cases E.symm u with
  | inl a=>cases E.symm v with
   | inl b=>simp[Z]
   | inr b =>
    simp only[ite_mul,one_mul,zero_mul,sum_ite_eq',gj,↓reduceIte]
    change (∑x:Fin N,J (o a) x*Htau b x)=(J*ad Htau) (o a) b;simp[dm]
  | inr a=>cases E.symm v with
   | inl b =>
    simp only[mul_ite,mul_one,mul_zero,sum_ite_eq',gj,↓reduceIte]
    have ar:(f4 Z W (-ad W) A) (Sum.inr a) (Sum.inl b) = -∑y:Fin N,J (o b) y*Htau a y:=by
     change -(J*ad Htau) (o b) a= _;simp[dm]
    have a6:(∑y:Fin N,Htau a y*J y (o b)) = -∑y:Fin N,J (o b) y*Htau a y:=by
     rw[<-k9];exact gF rfl fun y _ =>by dsimp only[J];rw[aJ.1 y (o b)];ring
    exact ar.trans a6.symm
   | inr b=>simp[A,dm]
 rw[ah,m6 L];set m':ℕ:=m+2-2*q;set N':ℕ:=m'+2*s
 let H':Matrix (Fin (2*s)) (Fin N') ℚ:=(nf m' s (nh a0)).map Int.cast
 have aN:(Nat.card (mE a0 m'):ℚ) =∑g : { u:Fin (2*s)->Fin N'//gg u },(H'.submatrix id g.1).det:=by
  have h:=gH (Int.cast (R:=ℚ)) (ni a0 m' ap);rw[d5,<-eq_intCast (Int.castRingHom ℚ),mO] at h
  have hm:((ng m' s (nh a0)).map (Int.castRingHom ℚ)) =H'*m2 ℚ N'*ad H':=by
   ext i j;dsimp only[H'];rw[m7]
   simp only[Matrix.map_apply,Int.coe_castRingHom,ng,m7,bQ,Int.cast_sub,bP]
  rw[h,hm,m6 H']
 rw[aN]
 classical
 let a3:=(univ:Finset { u:Fin (2*(q+s))->Fin N//gg u }).filter
  fun f=>∀i:Fin (2*q),(f.1 ⟨i.1,by omega⟩).1=i.1
 have aD:(∑f : { u:Fin (2*(q+s))->Fin N//gg u },(L.submatrix id f.1).det) =
  ∑f∈a3,(L.submatrix id f.1).det:=by
  rw[<-k6 univ (fun f : { u:Fin (2*(q+s))->Fin N//gg u } =>∀i:Fin (2*q),(f.1 ⟨i.1,by omega⟩).1=i.1)]
  suffices hz:(∑f∈univ.filter (fun f : { u:Fin (2*(q+s))->Fin N//gg u } =>
    ¬ ∀i:Fin (2*q),(f.1 ⟨i.1,by omega⟩).1=i.1),
   (L.submatrix id f.1).det)=0 by rw[hz,eu]
  refine sum_eq_zero fun f hf=> ?_
  have a5:∀k:Fin (2*(q+s)),k.1≤(f.1 k).1:=fun k =>mj f.2 k
  have bc:∃i:Fin (2*q),i.1<(f.1 ⟨i.1,by omega⟩).1:=by
   by_contra aU;apply (iJ hf).2;intro i;have h1:i.1≤(f.1 ⟨i.1,by omega⟩).1:=a5 ⟨i.1,by omega⟩
   have h2:¬i.1<(f.1 ⟨i.1,by omega⟩).1:=fun h=>aU ⟨i,h⟩;omega
  let p:ℕ->Prop:=fun k=>∃hk:k<2*q,k<(f.1 ⟨k,by omega⟩).1
  have aj:∃k,p k:=(by obtain⟨i,hi⟩:=bc;exact⟨i.1,i.2,hi⟩);let O:=Nat.find aj
  obtain⟨ai,b9⟩:=Nat.find_spec aj
  have aq:∀j:Fin (2*(q+s)),(L.submatrix id f.1) ⟨O,by omega⟩ j=0:=by
   intro j
   have he:(m8 q s).symm ⟨O,by omega⟩=Sum.inl ⟨O,ai⟩:=by apply (m8 q s).injective;ext;simp[m8]
   have aM:(L.submatrix id f.1) ⟨O,by omega⟩ j =(if f.1 j=o ⟨O,ai⟩ then 1 else 0):=by
    dsimp only[submatrix_apply,id_eq,L];rw[he];rfl
   rw[aM,if_neg];intro ba;have aR:(f.1 j).1=O:=gH Fin.val ba;by_cases aY:j.1 < O
   · have aO:=Nat.find_min aj aY;have h1:=a5 j;have aP:j.1<2*q:=by omega
     have h1':j.1≤(f.1 j).1:=h1
     have aS:(f.1 j).1=j.1:=by by_contra aW;exact aO ⟨aP,by change j.1<(f.1 j).1;omega⟩
     exact jf (aR.symm.trans aS) (ne_of_gt aY)
   · have hle:(f.1 ⟨O,by omega⟩).1≤(f.1 j).1 :=f.2.monotone (jd (by omega))
     have b8:O<(f.1 ⟨O,by omega⟩).1:=b9;omega
  exact det_eq_zero_of_row_eq_zero ⟨O,by omega⟩ aq
 rw[aD];refine jm (fun f hf=>⟨fun j:Fin (2*s) =>⟨(f.1 ⟨2*q+j.1,by omega⟩).1-2*q,by
    have hf2:(f.1 ⟨2*q+j.1,by omega⟩).1 < m+2+2*s:=(f.1 ⟨2*q+j.1,by omega⟩).2
    have aZ:2*q≤(f.1 ⟨2*q+j.1,by omega⟩).1:=gA (kK _ _) (mj f.2 ⟨2*q+j.1,by omega⟩)
    exact gp (gA (kK _ _) (mj f.2 ⟨2*q+j.1,by omega⟩)) (lt_of_lt_of_eq (f.1 ⟨2*q+j.1,by omega⟩).2
      (show m+2+2*s=2*q+(m+2-2*q+2*s) by omega))⟩,
   fun a b al=>by
    have aF:a.1 < b.1:=al
    have aX:(f.1 ⟨2*q+a.1,by omega⟩).1<(f.1 ⟨2*q+b.1,by omega⟩).1 :=f.2 (jc (by omega))
    have hga:2*q≤(f.1 ⟨2*q+a.1,by omega⟩).1 :=gA (kK _ _) (mj f.2 ⟨2*q+a.1,by omega⟩)
    exact jc (by omega)⟩) ?_ ?_ ?_ ?_
 · intro _ _;exact gj _
 · intro aL aB aK aA bd;have h1:=(iJ aB).2;have h2:=(iJ aA).2;apply gX;funext k;apply gI
   by_cases hk:k.1<2*q
   · exact(h1 ⟨k.1,hk⟩).trans (h2 ⟨k.1,hk⟩).symm
   · have hv:=gH Fin.val (ir (gH Subtype.val bd) ⟨k.1-2*q,by omega⟩);dsimp only at hv
     have hi:(⟨2*q+(k.1-2*q),by omega⟩:Fin (2*(q+s)))=k:=gI (by dsimp only;omega);rw[hi] at hv
     have hg1:2*q≤(aL.1 k).1 :=gA (by omega) (mj aL.2 k)
     have hg2:2*q≤(aK.1 k).1 :=gA (by omega) (mj aK.2 k);omega
 · intro g _
   refine⟨⟨fun k:Fin (2*(q+s)) =>if hk:k.1<2*q then ⟨k.1,by omega⟩
    else ⟨2*q+(g.1 ⟨k.1-2*q,by omega⟩).1,by
     have:=(g.1 ⟨k.1-2*q,by omega⟩).2;omega⟩,?_⟩,?_,?_⟩
   · intro a b al;have aF:a.1 < b.1:=al;by_cases ha:a.1<2*q<;>by_cases hb:b.1<2*q
     · simp[ha,hb,Fin.lt_def,aF]
     · simp[ha,hb,Fin.lt_def];omega
     · omega
     · simp only[ha,hb,↓reduceDIte,Fin.lt_def]
       have:(g.1 ⟨a.1-2*q,by omega⟩).1<(g.1 ⟨b.1-2*q,by omega⟩).1 :=g.2 (jc (by omega));omega
   · refine iK ⟨gj _,fun i=>by simp[i.2]⟩
   · apply gX;funext j;apply gI
     have aX:¬(2*q+j.1<2*q):=(by omega);simp[aX]
 · intro f hf;have av:=(iJ hf).2;let E:=m8 q s
   rw[<-det_reindex_self E.symm (L.submatrix id f.1)]
   have aT:(L.submatrix id f.1).reindex E.symm E.symm =f4 (1:Matrix (Fin (2*q)) (Fin (2*q)) ℚ) 0
     (of fun a b=>Htau a (f.1 (E (Sum.inl b))))
     (of fun a b=>Htau a (f.1 (E (Sum.inr b)))):=by
    ext x y;simp only[reindex_apply,submatrix_apply,Equiv.symm_symm,id_eq,L]
    have hH:∀z c,L (E z) c=match z with
     | Sum.inl a=>if c=o a then 1 else 0
     | Sum.inr a=>Htau a c:=by
     intro z c;dsimp only[L,submatrix_apply,E];rw[Equiv.symm_apply_apply];cases z<;>rfl
    change L (E x) (f.1 (E y))= _
    cases x with
    | inl a =>
     cases y with
     | inl b =>
      have aI:=hH (Sum.inl a) (f.1 (E (Sum.inl b)));dsimp only at aI;rw[aI]
      have bb:f.1 (E (Sum.inl b))=o b:=gI (av b);rw[bb];by_cases al:a=b
      · subst al;rw[if_pos rfl];exact(Matrix.one_apply_eq a).symm
      · have ak:o b≠o a:=fun h=>al (gI (gH Fin.val h).symm);rw[if_neg ak]
        exact(Matrix.one_apply_ne al).symm
     | inr b =>
      have aI:=hH (Sum.inl a) (f.1 (E (Sum.inr b)));dsimp only at aI;rw[aI]
      have b4:2*q≤(f.1 (E (Sum.inr b))).1:=by
       have h1:=mj f.2 (E (Sum.inr b));have h2:(E (Sum.inr b)).1=2*q+b.1:=(by simp[E,m8]);omega
      have aW:f.1 (E (Sum.inr b))≠o a:=fun h=>by
       have hv:(f.1 (E (Sum.inr b))).1=a.1:=gH Fin.val h;have:=a.2;omega
      rw[if_neg aW];rfl
    | inr a=>cases y<;>(rw[hH (Sum.inr a)];rfl)
   have b5:=gH Matrix.det aT;rw[det_fromBlocks_zero₁₂,det_one,en] at b5;rw[b5]
   congr 1;ext a b;have be:E (Sum.inr b)=⟨2*q+b.1,by omega⟩:=by ext;simp[E,m8]
   have b4:2*q≤(f.1 ⟨2*q+b.1,by omega⟩).1 :=gA (kK _ _) (mj f.2 ⟨2*q+b.1,by omega⟩)
   change Htau a (f.1 (E (Sum.inr b))) =H' a ⟨(f.1 ⟨2*q+b.1,by omega⟩).1-2*q,_⟩;rw[be]
   simp only[Htau,H',Matrix.map_apply,nf]
   congr 2<;>simp only[m',Nat.cast_sub b6,Nat.cast_sub b4,bR,bS,dX]<;>ring
private lemma nr {t : ℕ} (m R : ℕ) (hR1 : 1 ≤ R) (hRm : R ≤ m + 1)
 (o : Fin t → ℕ) (O : mB o) (w : Fin R → ℂ) (hw : ∀ j : Fin (R + 1),
  (∑ k : Fin R, w k * ((nm m o ⟨k.1, by omega⟩ ⟨j.1, by omega⟩ : ℚ) : ℂ)) = 0) :
 w=0:=by
 let q:ℕ:=(R+1)/2;let L:Fin (2*q)->Fin (m+2):=fun i=>⟨i.1,by omega⟩
 let M:Matrix (Fin (2*q)) (Fin (2*q)) ℂ :=((nm m o).submatrix L L).map (Rat.castHom ℂ)
 have a3:mJ M≠0:=by
  rw[<-mO,nq m q (by omega) (by omega) o O,eq_ratCast]
  exact Rat.cast_ne_zero.mpr (gq (gr _ (gn (iG (mG o _)))) (gn (iG (mG o _))))
 have ha:=mL (nn m o) L
 have Z:M.det≠0:=nc M ⟨fun i j=>by simpa[M] using gH (Rat.castHom ℂ) (ha.1 i j),
   fun i=>by simpa[M] using gH (Rat.castHom ℂ) (ha.2 i)⟩ a3
 let v:Fin (2*q)->ℂ:=fun i=>if hi:i.1 < R then w ⟨i.1,hi⟩ else 0
 have hv:vecMul v M=0:=funext fun j=>by
  simp only[vecMul,dotProduct,Pi.zero_apply,M,Matrix.map_apply,eq_ratCast,
   submatrix_apply,L,v]
  let a6:Fin R ↪ Fin (2*q):=⟨fun k=>⟨k.1,by omega⟩,fun _ _ h=>gI (by simpa using gH Fin.val h)⟩
  rw[<-sum_subset (subset_univ (univ.map a6)) (fun i _ a4=>by
   rw[dif_neg fun a5=>a4 (mem_map.mpr ⟨⟨i.1,a5⟩,gj _,rfl⟩),zero_mul]),sum_map]
  refine Eq.trans (gF rfl fun k _ => ?_) (hw ⟨j.1,by omega⟩)
  change (if h:k.1 < R then w ⟨k.1,h⟩ else 0)*_ = _;rw[dif_pos k.2];rfl
 have a0:=gH (fun x=>vecMul x M⁻¹) hv;rw[az,eX,jo M (iy Z),ay] at a0
 exact funext fun k=>by have:=ir a0 ⟨k.1,by omega⟩;simpa[v,k.2] using this
private lemma ns {t : ℕ} (m : ℕ) (h : Fin t → ℕ) (o : mB h) (w : Fin (m + 1) → ℂ)
 (hw : ∀ l : Fin (m + 2),
  (∑ k : Fin (m + 1), w k * ((nm m h ⟨k.1, by omega⟩ l : ℚ) : ℂ)) = 0) : w=0 :=
 nr m (m+1) (Nat.succ_pos m) (ip _) h o w hw
private lemma nu (o : ℤ) :
 ∀d:ℕ,(of fun i s:Fin d=>(ly (o+(i:ℤ)+(s:ℤ)) (s:ℤ):ℂ)).det=1
 | 0=>by simp
 | d+1=>by
  let M:ℤ->∀n:ℕ,Matrix (Fin n) (Fin n) ℤ:=fun z n =>of fun i s:Fin n=>ly (z+(i:ℤ)+(s:ℤ)) (s:ℤ)
  suffices hint:∀(n:ℕ) (z:ℤ),(M z n).det=1 by
   have h:=gH (Int.cast (R:=ℂ)) (hint (d+1) o);have hm:=(Int.castRingHom ℂ).map_det (M o (d+1))
   rw[Int.cast_one] at h;exact hm.symm.trans h
  intro n
  induction n with
  | zero=>intro _;simp
  | succ n ih =>
   intro z
   let E:Matrix (Fin (n+1)) (Fin (n+1)) ℤ:=of fun i j =>if i=j then 1 else if i.1=j.1+1 then -1
    else 0
   have a5:E.det=1:=by
    have am:E.BlockTriangular OrderDual.toDual:=fun i j al=>by
     have an:i.1 < j.1:=al;have ah:i≠j:=ne_of_lt al;have a8:i.1≠j.1+1:=(by omega);simp[E,ah,a8]
    rw[j9 E am];simp[E]
   let R:Matrix (Fin (n+1)) (Fin (n+1)) ℤ:=E*M z (n+1)
   have L:∀i:Fin n,R i.succ 0=0:=by
    intro i;have O:i.succ≠(⟨i.1,by omega⟩:Fin (n+1)):=iD (by simp)
    simp only[R,dm,E,M,of_apply,Fin.val_zero,dW,add_zero,lF,mul_one];rw[j3 i.succ ⟨i.1,by omega⟩ O]
    · simp[O]
    · rintro k ⟨aj,ai⟩
      rw[if_neg (Ne.symm aj),if_neg (by
       intro h;exact ai (gI (Nat.succ.inj h.symm)))]
   have Z:R.submatrix fY fY=M (z+1) n:=by
    ext i s;have O:i.succ≠(⟨i.1,by omega⟩:Fin (n+1)):=iD (by simp)
    simp only[submatrix_apply,R,dm,E,M,of_apply];rw[j3 i.succ ⟨i.1,by omega⟩ O]
    · simp only[↓reduceIte,O,Fin.val_succ,one_mul,cm]
      have a6:z+((i.1+1:ℕ):ℤ)+((s.1+1:ℕ):ℤ) =(z+(i:ℤ)+((s.1+1:ℕ):ℤ))+1:=by push_cast;ring
      rw[a6,lK _ _ (by intro ⟨_,h⟩;omega)];have a7:((s.1+1:ℕ):ℤ)-1=(s:ℤ):=by omega
      have a0:z+(i:ℤ)+((s.1+1:ℕ):ℤ)=(z+1)+(i:ℤ)+(s:ℤ):=(by push_cast;ring);rw[a7]
      rw[<-a0];ring
    · rintro k ⟨aj,ai⟩
      rw[if_neg (Ne.symm aj),if_neg (by
       intro h;exact ai (gI (Nat.succ.inj h.symm))),zero_mul]
   have ak:R 0 0=1:=by
    simp only[R,dm,E,M,of_apply,Fin.val_zero,dW,add_zero,lF,mul_one];rw[io 0]
    · simp
    · intro k _ hk;simp only[if_neg hk.symm,Nat.reduceEqDiff,↓reduceIte]
    · intro h;exact jf (gj _) h
   have a4:R.det=(M (z+1) n).det:=by
    rw[j5,ky];simp only[Fin.val_zero,pow_zero,one_mul,ak,Fin.succAbove_zero,Z,
     L,mul_zero,zero_mul,sum_const_zero,add_zero]
   have a3:R.det=E.det*(M z (n+1)).det:=det_mul E _;rw[a5,en,a4,ih (z+1)] at a3;exact a3.symm
private lemma nv {R C k : ℕ} (M : Matrix (Fin R) (Fin C) ℂ)
 (a0 : ∀ v : Fin R → ℂ, vecMul v M = 0 → v = 0)
 (f : Fin k → Fin R → ℂ) (g : Fin k → Fin C → ℂ) (o : ∀ i j, M i j = ∑ r : Fin k, f r i * g r j) :
 R≤k:=by
 by_contra hlt;have a5:k < R:=(by omega);let F:Matrix (Fin R) (Fin k) ℂ:=fun i r=>f r i
 let L:(Fin R->ℂ) →ₗ[ℂ] (Fin k->ℂ):=Matrix.vecMulLinear F;have Z:¬Function.Injective L:=fun hi=>by
  have a4:=LinearMap.finrank_le_finrank_of_injective hi;simp only[Module.finrank_fin_fun] at a4
  omega
 rw[injective_iff_map_eq_zero] at Z
 obtain⟨v,a3,O⟩:=by
  have a6:∃v,L v=0/\v≠0:=by by_contra h;exact Z fun v hv=>by by_contra hn;exact h ⟨v,hv,hn⟩
  exact a6
 apply O
 apply a0
 funext j;simp only[vecMul,dotProduct,Pi.zero_apply,o,fr];rw[ft]
 refine sum_eq_zero fun r _ => ?_
 have hr:(∑i:Fin R,v i*f r i)=0:=ir a3 r
 refine (show _ =(∑i:Fin R,v i*f r i)*g r j by
  rw[fs];exact gF rfl fun _ _ =>by ring).trans (by rw[hr,zero_mul])
private lemma nw {t : ℕ} (m : ℕ) (o : Fin t → ℕ) (a6 : mB o) :
 (∃(f g:Fin (m+1)->ℕ->ℂ),∀a b:ℕ,b < a->0 < b->(∀i:Fin t,o i < b) ->
   (Nat.card (mE (nk a b o) m):ℂ) =∑r:Fin (m+1),f r a*g r b) /\
 (∀k:ℕ,k < m+1 ->¬ ∃(f g:Fin k->ℕ->ℂ),∀a b:ℕ,b < a->0 < b->(∀i:Fin t,o i < b) ->
    (Nat.card (mE (nk a b o) m):ℂ) =∑r:Fin k,f r a*g r b):=by
 refine⟨?_,?_⟩
 · refine⟨fun r a=>(((a-1+(m-r.1)).choose (m-r.1):ℕ):ℂ),fun r b=>∑l:Fin (m+2),
     (((b-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℂ) *((nm m o ⟨r.1,by omega⟩ l:ℚ):ℂ),
    fun a b ao hb ai=> ?_⟩
   have hq:=gH (Rat.cast (K:=ℂ)) (np m o a6 a b ao hb ai);rw[Rat.cast_natCast] at hq;rw[hq]
   push_cast;refine gF rfl fun r _ =>by rw[fr];exact gF rfl fun _ _ =>by ring
 · intro k hk ⟨f,g,hfg⟩;let L:ℕ:=(univ.sup o)+1;let O:ℕ:=L+m+3
   let W:Matrix (Fin (m+1)) (Fin (m+2)) ℂ:=fun i j =>(Nat.card (mE (nk (O+i.1) (L+j.1) o) m):ℂ)
   have ai:∀(j:Fin (m+2)) (ah:Fin t),o ah < L+j.1:=fun j ah=>by
    have:o ah≤univ.sup o:=le_sup (f:=o) (gj ah);omega
   let Z:Matrix (Fin (m+1)) (Fin (m+1)) ℂ:=fun i r =>(((O+i.1-1+(m-r.1)).choose (m-r.1):ℕ):ℂ)
   let Vb:Matrix (Fin (m+2)) (Fin (m+2)) ℂ:=fun l j =>(((L+j.1-1+(m+1-l.1)).choose (m+1-l.1):ℕ):ℂ)
   let C:Matrix (Fin (m+1)) (Fin (m+2)) ℂ:=fun r l =>((nm m o ⟨r.1,by omega⟩ l:ℚ):ℂ)
   have hW:W=Z*C*Vb:=by
    ext i j;have hq:=gH (Rat.cast (K:=ℂ)) (np m o a6 (O+i.1) (L+j.1) (by omega) (by omega) (ai j))
    rw[Rat.cast_natCast] at hq;change (Nat.card (mE (nk (O+i.1) (L+j.1) o) m):ℂ)= _
    rw[hq];push_cast;change _ =∑l:Fin (m+2),(∑r:Fin (m+1),Z i r*C r l)*Vb l j
    simp_rw [sum_mul]
    rw[ft];exact gF rfl fun r _ =>gF rfl fun l _ =>by dsimp only[Z,C,Vb];ring
   have a4:Z.det≠0:=by
    let rev:Equiv.Perm (Fin (m+1)):=Fin.revPerm
    have a0:Z.submatrix id rev=of fun i s:Fin (m+1) =>(ly (((O-1:ℕ):ℤ)+(i:ℤ)+(s:ℤ)) (s:ℤ):ℂ):=by
     ext i s;change Z i s.rev= _;have aj:m-s.rev.1=s.1:=by rw[Fin.val_rev];have:=s.2;omega
     dsimp only[Z,of_apply];rw[aj]
     have a5:((O-1:ℕ):ℤ)+(i:ℤ)+(s:ℤ) =((O+i.1-1+s.1:ℕ):ℤ):=(by omega);rw[a5,lG];simp
    have hd:=gH Matrix.det a0;rw[nu] at hd
    have a7:(Z.submatrix id rev).det=i9 rev*Z.det:=by
     rw[<-det_transpose,show (Z.submatrix id rev).transpose =
      Z.transpose.submatrix rev id from rfl,Matrix.det_permute,det_transpose]
    rw[a7] at hd;exact fun h0=>by simp[h0] at hd
   have a3:Vb.det≠0:=by
    let rev:Equiv.Perm (Fin (m+2)):=Fin.revPerm
    have a0:Vb.transpose.submatrix id rev=of fun j s:Fin (m+2) =>
     (ly (((L-1:ℕ):ℤ)+(j:ℤ)+(s:ℤ)) (s:ℤ):ℂ):=by
     ext j s;change Vb s.rev j= _;have aj:m+1-s.rev.1=s.1:=by rw[Fin.val_rev];have:=s.2;omega
     dsimp only[Vb,of_apply];rw[aj]
     have a5:((L-1:ℕ):ℤ)+(j:ℤ)+(s:ℤ) =((L+j.1-1+s.1:ℕ):ℤ):=(by omega);rw[a5,lG];simp
    have hd:=gH Matrix.det a0;rw[nu] at hd
    have a7:(Vb.transpose.submatrix id rev).det=i9 rev*Vb.det:=by
     rw[<-det_transpose,show (Vb.transpose.submatrix id rev).transpose =
      Vb.submatrix rev id from rfl,Matrix.det_permute]
    rw[a7] at hd;exact fun h0=>by simp[h0] at hd
   have a8:∀v:Fin (m+1)->ℂ,vecMul v W=0->v=0:=by
    intro v hv;rw[hW,<-eX,<-eX] at hv;have ak:IsUnit Vb.det:=iy a3
    have an:vecMul (vecMul v Z) C=0:=by
     have h:=gH (fun z=>vecMul z Vb⁻¹) hv;rwa[eX,jo _ ak,ay,az] at h
    have am:vecMul v Z=0 :=ns m o a6 (vecMul v Z) fun l=>ir an l
    have al:IsUnit Z.det:=iy a4;have h:=gH (fun z=>vecMul z Z⁻¹) am;simpa[eX,jo _ al] using h
   have hle:m+1≤k:=nv W a8 (fun r i=>f r (O+i.1)) (fun r j=>g r (L+j.1))
    (fun i j=>hfg (O+i.1) (L+j.1) (by omega) (by omega) (ai j))
   omega
private lemma nx {K : Type*} [Field K] :
 ∀(t:ℕ) (u v:ℕ->Fin (t+2)->K) (R:Matrix (Fin t) (Fin (t+2)) K),∃(f g:lm->ℕ->K),∀a b:ℕ,
    (of (Fin.cases (u a) (Fin.cases (v b) R))).det =∑r:lm,f r a*g r b
 | 0,u,v,_ =>by
  refine⟨fun r a=>if r=0 then u a 0 else -u a 1,fun r b=>if r=0 then v b 1 else v b 0,fun a b=> ?_⟩
  rw[dp,Fin.sum_univ_two];simp only[of_apply,Fin.isValue,Fin.cases_zero,↓reduceIte,one_ne_zero]
  change u a 0*v b 1-u a 1*v b 0=u a 0*v b 1 +-u a 1*v b 0;ring
 | t+1,u,v,R=>by
  by_cases a3:∀j:Fin (t+3),R (Fin.last t) j=0
  · refine⟨fun _ _ =>0,fun _ _ =>0,fun a b=> ?_⟩
    simp only[zero_mul,sum_const_zero]
    exact det_eq_zero_of_row_eq_zero (Fin.last t).succ.succ fun j=>a3 j
  · have ao:∃o:Fin (t+3),R (Fin.last t) o≠0:=by
     by_contra h;exact a3 fun j=>by by_contra hj;exact h ⟨j,hj⟩
    obtain⟨o,a7⟩:=ao;set L:K:=R (Fin.last t) o
    let elim:(Fin (t+3)->K)->(Fin (t+2)->K):=fun a6 k =>
     a6 (o.succAbove k)-(R (Fin.last t) (o.succAbove k)/L)*a6 o
    let R':Matrix (Fin t) (Fin (t+2)) K:=fun i=>elim (R i.castSucc)
    obtain⟨f',g',aj⟩:=nx t (fun a=>elim (u a)) (fun b=>elim (v b)) R'
    let al:K:=(-1:K)^((Fin.last t).succ.succ.1+o.1)*L;refine⟨fun r a=>al*f' r a,g',fun a b=> ?_⟩
    let M:Matrix (Fin (t+3)) (Fin (t+3)) K :=of (Fin.cases (u a) (Fin.cases (v b) R))
    let Q:Matrix (Fin (t+3)) (Fin (t+3)) K:=of fun i j =>if i=j then 1
     else if i=o then -(R (Fin.last t) j/L)
     else 0
    have a8:Q.det=1:=by
     rw[det_succ_column Q o,io o]
     · have ai:(-1:K)^(o.1+o.1)=1:=by rw[<-two_mul,pow_mul];simp
       have a4:Q.submatrix o.succAbove o.succAbove=1:=by
        ext p q;simp only[submatrix_apply,Q,of_apply,one_apply];by_cases ah:p=q
        · subst ah;simp
        · rw[if_neg (fun h=>ah (Fin.succAbove_right_injective h)),if_neg (gL o p),if_neg ah]
       simp[Q,ai,a4]
     · intro i _ an;have:Q i o=0:=(by simp[Q,an]);rw[this];ring
     · intro h;exact jf (gj _) h
    have a0:M.det=(M*Q).det:=(by rw[ag,a8,eo]);change M.det= _
    rw[a0,j6 (M*Q) (Fin.last t).succ.succ,io o]
    · have a5:(M*Q) (Fin.last t).succ.succ o=L:=by
       simp only[dm,Q];rw[io o]
       · dsimp only[of_apply];rw[if_pos rfl,eo];rfl
       · intro i _ hi;simp[hi]
       · intro h;exact jf (gj _) h
      have a4:(M*Q).submatrix (Fin.last t).succ.succ.succAbove o.succAbove =
       of (Fin.cases (elim (u a)) (Fin.cases (elim (v b)) R')):=by
       have ak:∀(a6:Fin (t+3)),∀k:Fin (t+2),(M*Q) a6 (o.succAbove k)=elim (M a6) k:=by
        intro a6 k;have am:o.succAbove k≠o:=gL o k;simp only[dm,Q];rw[j3 (o.succAbove k) o am]
        · dsimp only[of_apply,elim];rw[if_pos rfl,if_neg am.symm,if_pos rfl,eo];ring
        · rintro i ⟨h1,h2⟩;simp[h1,h2]
       ext p k;simp only[submatrix_apply,ak,of_apply]
       have Z:(Fin.last t).succ.succ=Fin.last (t+2):=gI (by simp);rw[Z,a9]
       refine Fin.cases ?_ (fun p'=> ?_) p
       · rfl
       · refine Fin.cases ?_ (fun p''=> ?_) p'
         · rfl
         · rfl
      rw[a5,a4,aj a b];simp only[al,fr];exact gF rfl fun _ _ =>by ring
    · intro j _ O
      have a5:(M*Q) (Fin.last t).succ.succ j=0:=by
       simp only[dm,Q];rw[j3 j o O]
       · simp only[↓reduceIte,O.symm,mul_one,M,of_apply,Fin.cases_succ]
         change R (Fin.last t) j+L *-(R (Fin.last t) j/L)=0;rw[mul_neg,j0 _
          a7,add_neg_cancel]
       · rintro i ⟨h1,h2⟩;simp[h1,h2]
      rw[a5];ring
    · intro h;exact jf (gj _) h
private lemma ny {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) (M : Fin l → Fin l → ℕ → ℂ)
 (hM : ∀ lam : Fin l → ℕ, mB lam →
  (Nat.card (mE lam m) : ℂ) = Matrix.det fun i j : Fin l => M i j (lam i)) :
 False:=by
 obtain⟨t,rfl⟩:∃t:ℕ,l=t+2:=⟨l-2,by omega⟩;let h:Fin t->ℕ:=fun i=>t-i.1
 have o:mB h :=⟨fun a b L=>by have:a.1 < b.1:=L;dsimp[h];omega,fun i=>by have:=i.2;dsimp[h];omega⟩
 let u:ℕ->Fin (t+2)->ℂ:=fun a j=>M 0 j a;let v:ℕ->Fin (t+2)->ℂ:=fun b j=>M 1 j b
 let R:Matrix (Fin t) (Fin (t+2)) ℂ:=fun i j=>M i.succ.succ j (h i);obtain⟨f,g,Z⟩:=nx t u v R
 refine(nw m h o).2 2 (by omega) ⟨f,g,fun a b L hb O=> ?_⟩
 rw[hM (nk a b h) (nl o L hb O),<-Z a b];congr 1;ext i j
 refine Fin.cases rfl (Fin.cases rfl (fun _ =>rfl)) i
private def nC (k : ℤ) (x : ℕ) : ℤ :=ly ((x:ℤ)+k) k-ly ((x:ℤ)+k-2) (k-2)
private lemma nD {k : ℤ} (hk : k < 0) (x : ℕ) : nC k x=0:=by
 simp[nC,lE _ _ hk,lE _ _ (show k-2<0 by omega)]
private lemma nE (x : ℕ) : nC 0 x=1:=by simp[nC,lF,lE _ (-2) (by omega)]
private lemma nF (x : ℕ) : nC 1 x=(x:ℤ)+1:=by
 have h1:ly ((x:ℤ)+1) 1=(x:ℤ)+1:=by
  have:(x:ℤ)+1=((x+1:ℕ):ℤ):=(by push_cast;ring);rw[this,show (1:ℤ)=((1:ℕ):ℤ) from rfl,lG]
  simp
 simp[nC,h1,lE _ (-1) (by omega)]
private lemma nG {k : ℤ} (hk : 2 ≤ k) : nC k 0=0:=by
 obtain⟨r,rfl⟩:∃r:ℕ,k=((r+2:ℕ):ℤ):=⟨(k-2).toNat,by omega⟩;have h:((r+2:ℕ):ℤ)-2=(r:ℤ):=by omega
 simp only[nC,dW,zero_add,h,lG,Nat.choose_self,sub_self]
private lemma nI {k : ℤ} (hk : 1 ≤ k) (x : ℕ) :
 nC k (x+1)-nC k x=nC (k-1) (x+1):=by
 by_cases Z:k=1
 · subst Z;simp[nF,nE]
 · by_cases a3:k=2
   · subst a3
     simp only[nC,show (2:ℤ)-2=0 by omega,show (2:ℤ)-1=1 by omega,
      lF,show (1:ℤ)-2= -1 by omega,lE _ (-1) (by omega)]
     have hp:=lK ((x:ℤ)+2) 2 (by omega);have he:((x+1:ℕ):ℤ)+2=((x:ℤ)+2)+1:=by push_cast;ring
     have h:(x:ℤ)+2=((x+1:ℕ):ℤ)+1:=(by push_cast;ring);rw[he,hp,show (2:ℤ)-1=1 by omega,h];ring
   · have hk3:3≤k:=(by omega);simp only[nC];have a0:=lK ((x:ℤ)+k) k (by omega)
     have L:=lK ((x:ℤ)+k-2) (k-2) (by omega);have a5:((x+1:ℕ):ℤ)+k=((x:ℤ)+k)+1:=by push_cast;ring
     have h:((x+1:ℕ):ℤ)+k-2=((x:ℤ)+k-2)+1:=by push_cast;ring
     have o:(x:ℤ)+k=((x+1:ℕ):ℤ)+(k-1):=by push_cast;ring
     have a4:(x:ℤ)+k-2=((x+1:ℕ):ℤ)+(k-1)-2:=(by push_cast;ring);have O:k-2-1=k-1-2:=by ring
     rw[h,L,a5,a0,O,a4,o];ring
private lemma nJ {k : ℤ} (hk : 1 ≤ k) {r b : ℕ} (o : r ≤ b) :
 nC k b-nC k r=∑v∈Ico (r+1) (b+1),nC (k-1) v:=by
 induction b with
 | zero =>have L:r=0:=Nat.le_zero.mp o;subst L;simp
 | succ b ih =>
  rcases eq_or_lt_of_le o with rfl|hlt
  · simp
  · have h:r≤b:=by omega
    rw[Nat.Ico_succ_right_eq_insert_Ico (by omega),sum_insert right_notMem_Ico,<-ih h,<-nI hk b]
    ring
private lemma mh1_nK1 :∀(k:ℕ) (o:Fin k->ℕ) (r:ℕ),StrictAnti o->(∀i:Fin k,r ≤ o i) ->
 (Matrix.det fun i j:Fin (k+1) =>if hi:i.1 < k then nC ((i:ℤ)-(j:ℤ)+1) (o ⟨i.1,hi⟩)
  else nC ((k:ℤ)-(j:ℤ)) r) =
 (Nat.card { v:Fin k->ℕ // StrictAnti v/\(∀i:Fin k,r < v i/\v i ≤ o i) } : ℤ):=by
 intro k
 induction k with
 | zero =>
  intro aF r _ _
  have bh:(Matrix.det fun i j:Fin 1 =>if hi:i.1<0 then nC ((i:ℤ)-(j:ℤ)+1) (aF ⟨i.1,hi⟩)
   else nC ((0:ℤ)-(j:ℤ)) r)=1:=by
   change (of fun i j:Fin 1=> _).det=1;rw[Matrix.det_unique];exact nE r
  let _:Unique { v:Fin 0->ℕ // StrictAnti v/\∀i:Fin 0,r < v i/\v i≤aF i } :=
   {default:=⟨il,fun i=>il i,fun i=>il i⟩
    uniq:=fun x=>gX (funext fun i=>il i) }
  have aK:Nat.card { v:Fin 0->ℕ // StrictAnti v/\∀i:Fin 0,r < v i/\v i≤aF i }=1:=Nat.card_unique
  rw[aK];exact bh
 | succ k ih =>
  intro o r aD bc
  let M:Matrix (Fin (k+2)) (Fin (k+2)) ℤ:=fun i j =>
   if hi:i.1 < k+1 then nC ((i:ℤ)-(j:ℤ)+1) (o ⟨i.1,hi⟩)
   else nC (((k+1:ℕ):ℤ)-(j:ℤ)) r
  change M.det= _;let rK:Fin (k+2):=⟨k,by omega⟩;let rL:Fin (k+2):=Fin.last (k+1)
  let E:Matrix (Fin (k+2)) (Fin (k+2)) ℤ:=of fun i j =>if i=j then 1 else if i=rK/\j=rL then -1
   else 0
  have aX:E.det=1:=by
   have bG:E.BlockTriangular id:=fun i j aB=>by
    have aU:j.1 < i.1:=aB;have bg:i≠j:=ne_of_gt aB
    have bf:¬(i=rK/\j=rL):=(by rintro⟨rfl,rfl⟩;simp[rK,rL] at aU);simp[E,bg,bf]
   rw[jq bG];simp[E]
  have aW:M.det=(E*M).det:=(by rw[ag,aX,en]);rw[aW,det_succ_column (E*M) rL,io rL]
  · have bd:(-1:ℤ)^(rL.1+rL.1)=1:=by rw[<-two_mul,pow_mul];simp
    have c3:(E*M) rL rL=1:=by
     simp only[dm,E,of_apply];rw[io rL]
     · have aN:¬(rL.1 < k+1):=(by simp[rL]);simp[M,rL,nE]
     · intro j _ hj;rw[if_neg hj.symm,if_neg (by
        rintro⟨h,_⟩;have hv:=gH Fin.val h;simp[rK,rL] at hv),zero_mul]
     · intro h;exact jf (gj _) h
    rw[bd,c3,en,en];let sub:=(E*M).submatrix rL.succAbove rL.succAbove
    have aj:∀(i:Fin k) (j:Fin (k+1)),sub i.castSucc j=nC ((i:ℤ)-(j:ℤ)+1) (o i.castSucc):=by
     intro i j;simp only[sub,submatrix_apply,rL,a9,dm,E,of_apply]
     rw[io i.castSucc.castSucc]
     · have hi:i.1 < k+1:=by omega
       simp only[↓reduceIte,one_mul,M,Fin.val_castSucc,dif_pos hi];rfl
     · intro u _ hu
       rw[if_neg hu.symm,if_neg (by
        rintro⟨h,_⟩;have hv:=gH Fin.val h;simp[rK] at hv;omega),zero_mul]
     · intro h;exact jf (gj _) h
    have ak:∀j:Fin (k+1),sub (Fin.last k) j =nC (((k+1:ℕ):ℤ)-(j:ℤ)) (o (Fin.last k)) -
      nC (((k+1:ℕ):ℤ)-(j:ℤ)) r:=by
     intro j;have aZ:rK≠rL:=iD (by simp[rK,rL])
     simp only[sub,submatrix_apply,dm,E,of_apply]
     have bL:rL.succAbove (Fin.last k)=rK:=gI (by simp[rL,rK])
     have bM:(rL.succAbove j).1=j.1:=(by simp[rL]);rw[bL,j3 rK rL aZ]
     · have b5:rK.1 < k+1:=(by simp[rK]);have aN:¬(rL.1 < k+1):=by simp[rL]
       simp only[↓reduceIte,aZ,and_self,one_mul,cm,M,dif_pos b5,dif_neg aN,bM]
       have bj:(⟨rK.1,b5⟩:Fin (k+1))=Fin.last k:=gI (by simp[rK])
       have bi:(rK:ℤ)-(j:ℤ)+1=((k+1:ℕ):ℤ)-(j:ℤ):=(by simp[rK];omega);rw[bj,bi];ring
     · rintro u ⟨h1,h2⟩;rw[if_neg h1.symm,if_neg (fun h=>h2 h.2),zero_mul]
    by_cases bu:r ≤ o (Fin.last k)
    · have aq:∀j:Fin (k+1),sub (Fin.last k) j =
       ∑v∈Ico (r+1) (o (Fin.last k)+1),nC ((k:ℤ)-(j:ℤ)) v:=by
       intro j;rw[ak j,nJ (by have:=j.2;omega) bu]
       refine gF rfl fun v _ =>by congr 1;push_cast;ring
      have ap:sub.det=∑v∈Ico (r+1) (o (Fin.last k)+1),(Matrix.det fun i j:Fin (k+1) =>
        if hi:i.1 < k then nC ((i:ℤ)-(j:ℤ)+1) (o ⟨i.1,by omega⟩)
        else nC ((k:ℤ)-(j:ℤ)) v):=by
       rw[j6 sub (Fin.last k)]
       simp_rw [aq,mul_sum,sum_mul]
       rw[ft];refine gF rfl fun v _ => ?_
       change _ =(of fun i j:Fin (k+1)=>if hi:i.1 < k then nC ((i:ℤ)-(j:ℤ)+1) (o ⟨i.1,by omega⟩)
         else nC ((k:ℤ)-(j:ℤ)) v).det
       rw[j6 _ (Fin.last k)];refine gF rfl fun j _ => ?_
       have aS:¬((Fin.last k).1 < k):=(by simp);simp only[of_apply,dif_neg aS]
       congr 2;ext a b
       simp only[submatrix_apply,of_apply,a9,
        aj a (j.succAbove b),Fin.val_castSucc,dif_pos a.2]
       rfl
      change sub.det= _;rw[ap]
      have ar:∀v∈Ico (r+1) (o (Fin.last k)+1),(Matrix.det fun i j:Fin (k+1) =>
        if hi:i.1 < k then nC ((i:ℤ)-(j:ℤ)+1) (o ⟨i.1,by omega⟩)
        else nC ((k:ℤ)-(j:ℤ)) v) =
       (Nat.card { u:Fin k->ℕ // StrictAnti u/\∀i:Fin k,v < u i/\u i ≤ o i.castSucc } : ℤ):=by
       intro v hv;have b6:v ≤ o (Fin.last k):=by have:=mem_Ico.mp hv;omega
       exact ih (fun i:Fin k=>o i.castSucc) v (fun a b a7=>aD (js a7))
        (fun i=>gA b6 (iq (aD (kv i))))
      rw[gF rfl ar]
      classical
      let S_all:= { u:Fin (k+1)->ℕ //
                    StrictAnti u/\∀i:Fin (k+1),r < u i/\u i ≤ o i }
      let S_fib:ℕ->Type:=fun v=> { u:Fin k->ℕ //
       StrictAnti u/\∀i:Fin k,v < u i/\u i ≤ o i.castSucc }
      let aY:ℕ:=(univ.sup o)+1;let _:Finite S_all:=kQ (fun x:S_all=>fun i:Fin (k+1)=>(⟨x.1 i,by
        have h1:=(x.2.2 i).2;have h2:o i≤univ.sup o:=le_sup (f:=o) (gj i)
        omega⟩:Fin aY))
       (fun x y h=>gX <| funext fun i=>gH Fin.val (ir h i))
      let _:∀v:ℕ,Finite (S_fib v):=fun v=>kQ (fun x:S_fib v=>fun i:Fin k=>(⟨x.1 i,by
        have h1:=(x.2.2 i).2;have h2:o i.castSucc≤univ.sup o:=le_sup (f:=o) (gj i.castSucc)
        omega⟩:Fin aY))
       (fun x y h=>gX <| funext fun i=>gH Fin.val (ir h i))
      let _:∀v:ℕ,Fintype (S_fib v):=fun _ =>kR _;let bD:=Σ v:Ico (r+1) (o (Fin.last k)+1),S_fib v.1
      let _:Fintype bD:=Sigma.instFintype
      have a8:(∑v∈Ico (r+1) (o (Fin.last k)+1),(Nat.card (S_fib v):ℤ))=(Nat.card bD:ℤ):=by
       simp only[fE];rw[Fintype.card_sigma,Nat.cast_sum]
       exact(sum_coe_sort (Ico (r+1) (o (Fin.last k)+1)) (fun v=>(Fintype.card (S_fib v):ℤ))).symm
      change (∑v∈Ico (r+1) (o (Fin.last k)+1),(Nat.card (S_fib v):ℤ)) =(Nat.card S_all:ℤ)
      rw[a8];congr 1;refine jJ
       {toFun:=fun x =>
        ⟨Fin.snoc x.2.1 x.1.1,?_,?_⟩
        invFun:=fun u =>
         ⟨⟨u.1 (Fin.last k),mem_Ico.mpr ⟨(u.2.2 (Fin.last k)).1,jN (u.2.2 (Fin.last k)).2⟩⟩,
          ⟨fun i=>u.1 i.castSucc,fun a b a7=>u.2.1 (js a7),
           fun i=>⟨u.2.1 (kv i),(u.2.2 i.castSucc).2⟩⟩⟩
        left_inv:=fun x=>by
         rcases x with ⟨v,u⟩
         have h1:(⟨Fin.snoc (α:=fun _ =>ℕ) u.1 v.1 (Fin.last k),
          mem_Ico.mpr ⟨by simpa using (mem_Ico.mp v.2).1,by simpa using (mem_Ico.mp v.2).2⟩⟩ :
          Ico (r+1) (o (Fin.last k)+1))=v:=gX (by simp)
         refine Sigma.ext h1 ?_
         have aJ:∀(aP aO:Ico (r+1) (o (Fin.last k)+1)) (hv:aP=aO) (a:S_fib aP.1) (b:S_fib aO.1),
          (∀i:Fin k,a.1 i=b.1 i)->HEq a b:=by
          rintro _ _ rfl a b h;exact heq_of_eq (gX (funext h))
         exact aJ _ _ h1 _ _ fun i=>by simp
        right_inv:=fun u=>gX <| funext fun i =>
         Fin.lastCases (by dsimp only;exact Fin.snoc_last _ _)
          (fun i'=>by dsimp only;exact ju _ _ i') i }
      · intro a b
        refine Fin.lastCases ?_ (fun a'=> ?_) a <;> refine Fin.lastCases ?_ (fun b'=> ?_) b
        · intro a7;exact jf a7 (lt_irrefl _)
        · intro a7;exact jf a7 (not_lt_of_ge (Fin.le_last _))
        · intro _;simp[(x.2.2.2 a').1]
        · intro a7;simp only[ju];exact x.2.2.1 (Fin.castSucc_lt_castSucc_iff.mp a7)
      · intro i;have hv:=mem_Ico.mp x.1.2;refine Fin.lastCases ?_ (fun i'=> ?_) i
        · simp only[Fin.snoc_last];exact⟨by omega,by omega⟩
        · simp only[ju];have bU:=x.2.2.2 i';exact⟨by omega,bU.2⟩
    · exact jf (bc (Fin.last k)) bu
  · intro i _ bk
    have bp:(E*M) i rL=0:=by
     by_cases bl:i=rK
     · subst bl;simp only[dm,E,of_apply];rw[j3 rK rL bk]
       · have b5:rK.1 < k+1:=(by simp[rK]);have aN:¬(rL.1 < k+1):=by simp[rL]
         simp only[↓reduceIte,bk,and_self,one_mul,cm,M,dif_pos b5,dif_neg aN]
         have h1:(rK:ℤ)-(rL:ℤ)+1=0:=(by simp[rK,rL]);have h2:((k+1:ℕ):ℤ)-(rL:ℤ)=0:=by simp[rL]
         rw[h1,h2,nE,nE];ring
       · rintro u ⟨h1,h2⟩;rw[if_neg h1.symm,if_neg (fun h=>h2 h.2),zero_mul]
     · simp only[dm,E,of_apply];rw[io i]
       · have b4:i.1 < k:=by
          have h1:=i.2;have h2:i.1≠k+1:=jG bk;have h3:i.1≠k:=jG bl;omega
         have bT:i.1 < k+1:=(by omega);simp only[↓reduceIte,one_mul,M,bT]
         exact nD (by simp[rL];omega) _
       · intro u _ hu;rw[if_neg hu.symm,if_neg (fun h=>bl h.1),zero_mul]
       · intro h;exact jf (gj _) h
    rw[bp];ring
  · intro h;exact jf (gj _) h
private lemma mh1_nK2 :∀{l:ℕ} (o:Fin l->ℕ),mB o ->Nat.card (mE o 1) =
  Nat.card { v:Fin l->ℕ//(∀i:Fin l,v i ≤ o i) /\
   ∀i j:Fin l,i < j->0 < v j->v j < v i }:=fun {l} o ai=>by
 have al:∀(x:mE o 1) (i:Fin l) (d:ℕ),d < o i ->(x.1 i.1 (i.1+d)=1 ↔
   d<((range (o i)).filter fun c=>x.1 i.1 (i.1+c)=1).card):=fun x i d hd=>by
  have bB:∀a b,a≤b->b < o i->x.1 i.1 (i.1+b)=1->x.1 i.1 (i.1+a)=1 :=fun a b _ _ h1=>by
    have:=x.2.2.2.1 i (i.1+a) (i.1+b) (by omega) (by omega) (by omega)
    have:=x.2.2.1 i.1 (i.1+a) ⟨i.2,by omega,by simp only[Fin.eta];omega⟩;omega
  refine⟨fun h1=>by simpa using jX (s:=range (d+1)) fun c hc =>iK ⟨gQ (by have:=je hc;omega),
    bB c d (by have:=je hc;omega) hd h1⟩,fun b4=> ?_⟩
  by_contra aZ;exact not_le_of_gt b4 (gA (jX fun c hc=>gQ
   (by by_contra h;exact aZ (bB d c (by omega) (je (iJ hc).1) (iJ hc).2))) (card_range d).le)
 refine jJ
  {toFun:=fun x =>
   let v:Fin l->ℕ:=fun i =>((range (o i)).filter fun d=>x.1 i.1 (i.1+d)=1).card
   ⟨v,fun i=>gA (card_filter_le _ _) (by simp),fun i j aB hvj=>by
     have aV:∀(r:ℕ) (hr:r+1 < l),0 < v ⟨r+1,hr⟩->v ⟨r+1,hr⟩ < v ⟨r,g9 hr⟩:=by
      intro r hr be;let a3:Fin l:=⟨r,g9 hr⟩;let L:Fin l:=⟨r+1,hr⟩;have bw:0 < v L:=be
      have b8:v L ≤ o L:=gA (card_filter_le _ _) (by simp);have hlr:o L < o a3:=ai.1 (jc (hC r))
      have h1:x.1 (r+1) ((r+1)+(v L-1))=1 :=
       (al x L (v L-1) (by omega)).mpr (Nat.sub_lt bw zero_lt_one)
      have bY:x.1 (r+1) (r+v L)≤x.1 r (r+v L) :=x.2.2.2.2 a3 L (r+v L) (jd (Nat.le_succ r))
        (by change r≤_;omega) (by change r+v L < r+o a3;omega)
        (by change r+1≤_;omega) (by change r+v L < r+1+o L;omega)
      have bO:(r+1)+(v L-1)=r+v L:=(by omega);rw[bO] at h1
      have bH:x.1 r (r+v L)≤1 :=x.2.2.1 r (r+v L) ⟨a3.2,by omega,by change r+v L < r+o a3;omega⟩
      have bo:x.1 r (r+v L)=1:=(by omega);exact(al x a3 (v L) (by omega)).mp bo
     have c0:∀(s:ℕ) (hs:i.1+(s+1) < l),0 < v ⟨i.1+(s+1),hs⟩->v ⟨i.1+(s+1),hs⟩ < v i:=by
      intro s;induction s with
      | zero=>intro hs hp;exact aV i.1 hs hp
      | succ s ih =>
       intro hs hp;have h1:=aV (i.1+(s+1)) hs hp;exact lt_trans h1 (ih (g9 hs) (by omega))
     have aU:i.1 < j.1:=aB;let s:=j.1-i.1-1;have ba:i.1+(s+1)=j.1:=by omega
     have ao:(⟨i.1+(s+1),ba▸j.2⟩:Fin l)=j:=gI ba
     simpa[ao] using c0 s (ba▸j.2) (by rwa[ao])⟩
   invFun:=fun v =>
    ⟨fun i j =>if hi:i < l then
      if i≤j/\j < i+v.1 ⟨i,hi⟩ then 1 else 0
     else 0,
     ⟨fun i j bJ=>by
      by_cases hi:i < l
      · dsimp only;rw[dif_pos hi,if_neg];rintro⟨h1,h2⟩;have:=v.2.1 ⟨i,hi⟩;exact bJ ⟨hi,h1,by omega⟩
      · simp[hi],
      fun i j _ =>by dsimp only;split_ifs<;>omega,fun i bF bE h1 h12 _ =>by
       dsimp only;rw[dif_pos i.2,dif_pos i.2];split_ifs<;>omega,
      fun O a0 j bz c7 _ h2a _ =>by
       rcases eq_or_lt_of_le bz with rfl|b4
       · exact ip _
       · dsimp only;rw[dif_pos a0.2,dif_pos O.2];simp only[Fin.eta]
         by_cases bC:a0.1≤j/\j < a0.1+v.1 a0
         · rw[if_pos bC];have bt:0 < v.1 a0:=(by omega);have bK:O.1 < a0.1:=b4
           have aI:∀(d:ℕ) (hd:O.1+d < l),0 < v.1 ⟨O.1+d,hd⟩->d+v.1 ⟨O.1+d,hd⟩≤v.1 O:=by
            intro d;induction d with
            | zero =>
             intro hd _;simp only[zero_add];have:(⟨O.1+0,hd⟩:Fin l)=O:=gI (Nat.add_zero _);rw[this]
            | succ d ihd =>
             intro hd bW;have br:O.1+d < l:=g9 hd
             have aA:v.1 ⟨O.1+(d+1),hd⟩ < v.1 ⟨O.1+d,br⟩ :=v.2.2 ⟨O.1+d,br⟩ ⟨O.1+(d+1),hd⟩
               (jc (by omega)) bW
             have bv:=ihd br (by omega);omega
           have bq:O.1+(a0.1-O.1)=a0.1:=(by omega);have bA:O.1+(a0.1-O.1) < l:=by omega
           have ao:(⟨O.1+(a0.1-O.1),bA⟩:Fin l)=a0:=gI bq;have bI:=aI (a0.1-O.1) bA (by rwa[ao])
           rw[ao] at bI;rw[if_pos ⟨c7,by omega⟩]
         · rw[if_neg bC];exact iw _⟩⟩
   left_inv:=fun x=>by
    apply gX;funext i j
    by_cases hi:i < l
    · dsimp only;rw[dif_pos hi];by_cases hj:i≤j/\j < i+o ⟨i,hi⟩
      · have bH:=x.2.2.1 i j ⟨hi,hj.1,hj.2⟩
        let vi:=((range (o ⟨i,hi⟩)).filter fun d=>x.1 i (i+d)=1).card
        have hp:=al x ⟨i,hi⟩ (j-i) (by omega)
        rw[show i+(j-i)=j by omega] at hp;change x.1 i j=1↔j-i < vi at hp;split_ifs with hc<;>omega
      · rw[if_neg (by
         rintro⟨h1,h2⟩
         have bz:((range (o ⟨i,hi⟩)).filter fun d=>x.1 i (i+d)=1).card ≤
          o ⟨i,hi⟩:=gA (card_filter_le _ _) (by simp)
         exact hj ⟨h1,by omega⟩)]
        exact(x.2.1 i j fun⟨_,h⟩=>hj h).symm
    · dsimp only;rw[dif_neg hi];exact(x.2.1 i j fun⟨h,_⟩=>hi h).symm
   right_inv:=fun v=>by
    apply gX;funext i;dsimp only
    have hvi:=v.2.1 i;have bn:((range (o i)).filter fun d =>(if hi:i.1 < l then
      if i.1 ≤ i.1+d/\i.1+d < i.1+v.1 ⟨i.1,hi⟩ then (1:ℕ) else 0
     else 0)=1)=range (v.1 i):=by
     ext d;simp only[mem_filter,mem_range,i.2,↓reduceDIte,Fin.eta];constructor
     · rintro⟨_,h⟩;split_ifs at h with hc;omega
     · intro hd;exact⟨by omega,if_pos ⟨by omega,by omega⟩⟩
    rw[bn,card_range] }
private lemma nK :
 ∀{l:ℕ} (o:Fin l->ℕ),mB o ->(Nat.card (mE o 1):ℤ) =
   Matrix.det fun i j:Fin l=>nC ((i:ℤ)-(j:ℤ)+1) (o i):=by
 intro l
 induction l with
 | zero =>
  intro o _
  have h0:Nat.card (mE o 1)=1:=by
   let _:Unique (mE o 1) :=
    {default:=⟨fun _ _ =>0,fun _ _ _ =>rfl,fun _ _ _ =>iw _,
     fun i=>il i,fun i=>il i⟩
     uniq:=fun x=>gX <| funext fun i=>funext fun j =>
      x.2.1 i j fun⟨hi,_⟩=>Nat.not_lt_zero i hi }
   exact Nat.card_unique
  rw[h0];have bX:(of fun i j:Fin 0=>nC ((i:ℤ)-(j:ℤ)+1) (o i)).det=1 :=Matrix.det_isEmpty
  exact bX.symm
 | succ l ih =>
  intro o ai;let Z:Fin l->ℕ:=fun i=>o i.castSucc
  have an:mB Z :=⟨fun a b a7=>ai.1 (js a7),fun i=>ai.2 i.castSucc⟩;let c:=o (Fin.last l)
  have a5:∀j:Fin (l+1),nC (((l:ℕ):ℤ)-(j:ℤ)+1) c =(if j=Fin.last l then 1 else 0) +
     ∑r∈Ico 1 (c+1),nC ((l:ℤ)-(j:ℤ)) r:=by
   intro j;have ht:=nJ (k:=(l:ℤ)-(j:ℤ)+1) (by have:=j.2;omega) (iw c)
   have h0:nC ((l:ℤ)-(j:ℤ)+1) 0=if j=Fin.last l then 1 else 0:=by
    by_cases aT:j=Fin.last l
    · subst aT;simp[nF]
    · have bN:j.1 < l:=Fin.val_lt_last aT;rw[if_neg aT,nG (by omega)]
   have b9:(l:ℤ)-(j:ℤ)+1-1=(l:ℤ)-(j:ℤ):=(by ring);rw[h0,b9] at ht;linarith
  have a6:(Matrix.det fun i j:Fin (l+1) =>nC ((i:ℤ)-(j:ℤ)+1) (o i)) =
   (Matrix.det fun i j:Fin l=>nC ((i:ℤ)-(j:ℤ)+1) (Z i)) +
   ∑r∈Ico 1 (c+1),(Matrix.det fun i j:Fin (l+1) =>if hi:i.1 < l then nC ((i:ℤ)-(j:ℤ)+1) (Z ⟨i.1,hi⟩)
    else nC ((l:ℤ)-(j:ℤ)) r):=by
   change (of fun i j:Fin (l+1)=>nC ((i:ℤ)-(j:ℤ)+1) (o i)).det= _;rw[j6 _ (Fin.last l)]
   have h1:(∑j:Fin (l+1),(-1:ℤ)^((Fin.last l).1+j.1) *
    nC (((Fin.last l:ℕ):ℤ)-(j:ℤ)+1) (o (Fin.last l)) *
    ((of fun i j:Fin (l+1)=>nC ((i:ℤ)-(j:ℤ)+1) (o i)).submatrix
     (Fin.last l).succAbove j.succAbove).det) =
    (Matrix.det fun i j:Fin l=>nC ((i:ℤ)-(j:ℤ)+1) (Z i)) +∑j:Fin (l+1),∑r∈Ico 1 (c+1),
     (-1:ℤ)^((Fin.last l).1+j.1)*nC ((l:ℤ)-(j:ℤ)) r *((of fun i j:Fin (l+1) =>
      nC ((i:ℤ)-(j:ℤ)+1) (o i)).submatrix
      (Fin.last l).succAbove j.succAbove).det:=by
    have aA:∀j:Fin (l+1),(-1:ℤ)^((Fin.last l).1+j.1) *
      nC (((Fin.last l:ℕ):ℤ)-(j:ℤ)+1) (o (Fin.last l)) *((of fun i j:Fin (l+1) =>
       nC ((i:ℤ)-(j:ℤ)+1) (o i)).submatrix
       (Fin.last l).succAbove j.succAbove).det =
     (-1:ℤ)^((Fin.last l).1+j.1)*(if j=Fin.last l then 1 else 0) *((of fun i j:Fin (l+1) =>
       nC ((i:ℤ)-(j:ℤ)+1) (o i)).submatrix
       (Fin.last l).succAbove j.succAbove).det +
     ∑r∈Ico 1 (c+1),(-1:ℤ)^((Fin.last l).1+j.1)*nC ((l:ℤ)-(j:ℤ)) r *((of fun i j:Fin (l+1) =>
       nC ((i:ℤ)-(j:ℤ)+1) (o i)).submatrix
       (Fin.last l).succAbove j.succAbove).det:=fun j=>by
     simp only[Fin.val_last,a5 j,c,eI,add_mul,fr,fs]
    simp_rw [aA,sum_add_distrib]
    congr 1;rw[io (Fin.last l)]
    · have hp:(-1:ℤ)^((Fin.last l).1+(Fin.last l).1)=1:=by
       rw[<-two_mul,pow_mul];simp
      simp only[↓reduceIte,hp,mul_one,one_mul];exact gH Matrix.det (by ext a b;simp[Z])
    · intro j _ aT;simp[aT]
    · intro h;exact jf (gj _) h
   change (∑j:Fin (l+1),_)= _;simp only[of_apply];rw[h1];congr 1;rw[ft]
   refine gF rfl fun r _ => ?_
   change _ =(of fun i j:Fin (l+1)=>if hi:i.1 < l then nC ((i:ℤ)-(j:ℤ)+1) (Z ⟨i.1,hi⟩) else nC
     ((l:ℤ)-(j:ℤ)) r).det
   rw[j6 _ (Fin.last l)];refine gF rfl fun j _ => ?_
   have aN:¬((Fin.last l).1 < l):=(by simp);simp only[of_apply,dif_neg aN];congr 2;ext a b
   simp only[submatrix_apply,a9,of_apply,Fin.val_castSucc,dif_pos a.2];rfl
  rw[a6,<-ih Z an,mh1_nK2 o ai,mh1_nK2 Z an];have aL:∀r∈Ico 1 (c+1),(Matrix.det fun i j:Fin (l+1) =>
    if hi:i.1 < l then nC ((i:ℤ)-(j:ℤ)+1) (Z ⟨i.1,hi⟩)
    else nC ((l:ℤ)-(j:ℤ)) r) =
   (Nat.card { u:Fin l->ℕ // StrictAnti u/\∀i:Fin l,r < u i/\u i≤Z i } : ℤ):=fun r hr =>
   mh1_nK1 l Z r an.1 fun i =>gA (by have:=mem_Ico.mp hr;omega)
     (iq (ai.1 (kv i)))
  rw[gF rfl aL]
  classical
  let T_all:= { v:Fin (l+1)->ℕ//(∀i,v i ≤ o i) /\
                ∀i j,i < j->0 < v j->v j < v i }
  let T_zero:= { v:Fin l->ℕ//(∀i,v i≤Z i) /\
                 ∀i j,i < j->0 < v j->v j < v i }
  let T_pos:ℕ->Type:=fun r=> { u:Fin l->ℕ // StrictAnti u/\∀i:Fin l,r < u i/\u i≤Z i }
  let aY:=(univ.sup o)+1;let _:Finite T_zero:=kQ (fun x:T_zero=>fun i:Fin l=>(⟨x.1 i,by
    have:=x.2.1 i;have:=le_sup (f:=o) (gj i.castSucc);dsimp[Z] at *;omega⟩ :
    Fin aY))
   (fun x y h=>gX <| funext fun i=>gH Fin.val (ir h i))
  let _:∀r:ℕ,Finite (T_pos r):=fun r=>kQ (fun x:T_pos r=>fun i:Fin l=>(⟨x.1 i,by
    have:=(x.2.2 i).2;have:=le_sup (f:=o) (gj i.castSucc)
    dsimp[Z] at *;omega⟩:Fin aY))
   (fun x y h=>gX <| funext fun i=>gH Fin.val (ir h i))
  let _:Fintype T_zero:=kR _;let _:∀r,Fintype (T_pos r):=fun _ =>kR _;let av:=Σ r:Ico 1 (c+1),T_pos
   r.1
  let _:Fintype av:=Sigma.instFintype;let aM:=T_zero⊕av;let _:Fintype aM:= @instFintypeSum T_zero
   av _ _
  have ah:(Nat.card T_zero:ℤ) +(∑r∈Ico 1 (c+1),(Nat.card (T_pos r):ℤ))=(Nat.card aM:ℤ):=by
   rw[Nat.card_eq_fintype_card (α:=aM)];change _ =((Fintype.card (T_zero⊕av):ℕ):ℤ)
   rw[Fintype.card_sum,Fintype.card_sigma];push_cast;congr 1
   · exact gH Nat.cast Nat.card_eq_fintype_card
   · rw[<-sum_coe_sort (Ico 1 (c+1)) fun r=>(Nat.card (T_pos r):ℤ)];exact gF rfl fun r _ =>by rw[fE]
  change (Nat.card T_all:ℤ) =(Nat.card T_zero:ℤ)+∑r∈Ico 1 (c+1),(Nat.card (T_pos r):ℤ)
  rw[ah];congr 1;refine jJ
   {toFun:=fun v =>
    if aw:v.1 (Fin.last l)=0 then
     Sum.inl ⟨fun i=>v.1 i.castSucc,fun i=>v.2.1 i.castSucc,
      fun a b a7 hp=>v.2.2 a.castSucc b.castSucc
       (js a7) hp⟩
    else
     Sum.inr ⟨⟨v.1 (Fin.last l),mem_Ico.mpr ⟨Nat.pos_of_ne_zero aw,jN (v.2.1 (Fin.last l))⟩⟩,
      ⟨fun i=>v.1 i.castSucc,fun a b a7=>v.2.2 a.castSucc b.castSucc (js a7)
        (lt_trans (Nat.pos_of_ne_zero aw) (v.2.2 b.castSucc (Fin.last l) (kv b)
          (Nat.pos_of_ne_zero aw))),
       fun i=>⟨v.2.2 i.castSucc (Fin.last l) (kv i) (Nat.pos_of_ne_zero aw),v.2.1 i.castSucc⟩⟩⟩
    invFun:=fun s=>match s with
     | Sum.inl u=>⟨Fin.snoc u.1 0,fun i=>Fin.lastCases (by simp) (fun i'=>by
       simpa[ju] using u.2.1 i') i,
      fun i j aB hp=>by
       refine Fin.lastCases ?_ (fun j'=> ?_) j aB hp
       · simp[Fin.snoc_last]
       · refine Fin.lastCases (fun h _ =>jf h (not_lt_of_ge (Fin.le_last _))) (fun i' h bx=> ?_) i
         simp only[ju] at bx ⊢;exact u.2.2 i' j' (Fin.castSucc_lt_castSucc_iff.mp h) bx⟩
     | Sum.inr ⟨r,u⟩=>⟨Fin.snoc u.1 r.1,fun i=>Fin.lastCases (by simp;have:=mem_Ico.mp r.2;omega)
       (fun i'=>by simpa[ju] using (u.2.2 i').2) i,
      fun i j aB _ =>by
       refine Fin.lastCases ?_ (fun j'=> ?_) j aB
       · refine Fin.lastCases (fun h=>jf h (lt_irrefl _))
          (fun i' _ =>by simp[(u.2.2 i').1]) i
       · refine Fin.lastCases (fun h=>jf h (not_lt_of_ge (Fin.le_last _))) (fun i' h=>by
           simp only[ju];exact u.2.1 (Fin.castSucc_lt_castSucc_iff.mp h)) i⟩
    left_inv:=fun v=>by
     by_cases aw:v.1 (Fin.last l)=0
     · simp only[aw,↓reduceDIte];apply gX
       funext i;refine Fin.lastCases (by simp[aw]) (fun i'=>by simp) i
     · simp only[aw,↓reduceDIte];apply gX
       funext i;refine Fin.lastCases (by simp) (fun i'=>by simp) i
    right_inv:=fun s=>by
     rcases s with u|⟨r,u⟩
     · simp[Fin.snoc_last]
     · have bb:r.1≠0:=by have:=mem_Ico.mp r.2;omega
       have am:Fin.snoc (α:=fun _ =>ℕ) u.1 r.1 (Fin.last l)=r.1:=by simp
       have aR:Fin.snoc (α:=fun _ =>ℕ) u.1 r.1 (Fin.last l)≠0:=am.symm▸bb;simp only[aR,↓reduceDIte]
       congr 1
       have h1:(⟨Fin.snoc (α:=fun _ =>ℕ) u.1 r.1 (Fin.last l),mem_Ico.mpr
        ⟨Nat.pos_of_ne_zero aR,jN (by simp[am];have:=mem_Ico.mp r.2;omega)⟩⟩ :
        Ico 1 (c+1))=r:=gX am
       refine Sigma.ext h1 ?_
       have aJ:∀(a3 L:Ico 1 (c+1)) (hr:a3=L) (a:T_pos a3.1) (b:T_pos L.1),
        (∀i:Fin l,a.1 i=b.1 i)->HEq a b:=by
        rintro _ _ rfl a b h;exact heq_of_eq (gX (funext h))
       exact aJ _ _ h1 _ _ fun i=>by simp }
private lemma nL (l m : ℕ) (hl : 1 ≤ l) :
 (∃M:Fin l->Fin l->ℕ->ℂ,∀o:Fin l->ℕ,mB o ->
   (Nat.card (mE o m):ℂ)=Matrix.det fun i j:Fin l=>M i j (o i)) ↔
 (l=1\/m≤1):=by
 constructor
 · intro ⟨M,hM⟩;by_contra Z;exact ny (by omega) (by omega) M hM
 · rintro(rfl|O)
   · refine⟨fun _ _ x=>(((x+m).choose m:ℕ):ℂ),fun o _ => ?_⟩
     rw[mI];change _ =(of fun i j:Fin 1=>(((o i+m).choose m:ℕ):ℂ)).det;rw[Matrix.det_unique];rfl
   · rcases (show m=0\/m=1 by omega) with rfl|rfl
     · refine⟨fun i j _ =>if i=j then 1 else 0,fun o _ => ?_⟩
       rw[mH]
       have:(fun i j:Fin l=>if i=j then (1:ℂ) else 0) =(1:Matrix (Fin l) (Fin l) ℂ):=by
        ext i j;simp[one_apply]
       rw[this,det_one];simp
     · refine⟨fun i j x=>(nC ((i:ℤ)-(j:ℤ)+1) x:ℂ),fun o L=> ?_⟩
       have h:=gH (Int.cast (R:=ℂ)) (nK o L)
       have O:=(Int.castRingHom ℂ).map_det (of fun i j:Fin l=>nC ((i:ℤ)-(j:ℤ)+1) (o i));rw[d5] at h
       exact h.trans O
private lemma nM {K : Type*} [Field K] [CharZero K]
 (P : Polynomial K) (B : ℕ) (h : ∀ n : ℕ, B ≤ n → P.eval (n : K) = 0) : P=0:=by
 classical
 by_contra Z;let S:Finset K:=(range (P.natDegree+1)).image fun d:ℕ=>((B+d:ℕ):K)
 have o:S⊆P.roots.toFinset:=by
  intro x hx;obtain⟨d,_,rfl⟩:=mem_image.mp hx
  exact Multiset.mem_toFinset.mpr ((jT Z).mpr (h (B+d) (kK B d)))
 have L:S.card=P.natDegree+1:=by
  rw[card_image_of_injective _ fun a b O =>Nat.add_left_cancel (Nat.cast_injective O),card_range]
 have hle:S.card≤P.natDegree :=gA (jX o)
   (gA (Multiset.toFinset_card_le P.roots) (Polynomial.card_roots' P))
 omega
private lemma nN {K : Type*} [Field K] [CharZero K] (F : MvPolynomial lm K) (B D : ℕ)
 (h : ∀ a b : ℕ, B ≤ b → b + D ≤ a → MvPolynomial.eval ![((a : ℕ) : K), (b : K)] F = 0) :
 F=0:=by
 classical
 let e:=MvPolynomial.finSuccEquiv K 1
 suffices he:e F=0 from e.injective (he.trans (map_zero e).symm)
 have o:∀b:ℕ,B≤b ->(e F).map (MvPolynomial.eval (fun _:Fin 1=>(b:K)))=0:=by
  intro b hb;refine nM _ (b+D) fun a ha=> ?_
  rw[<-MvPolynomial.eval_eq_eval_mv_eval']
  have L:Fin.cons ((a:K)) (fun _:Fin 1=>(b:K))=![(a:K),(b:K)]:=by ext i;fin_cases i<;>rfl
  rw[L];exact h a b hb ha
 refine Polynomial.ext fun d=> ?_
 rw[aG];let G:MvPolynomial (Fin 1) K:=(e F).coeff d;let e1:=MvPolynomial.finSuccEquiv K 0
 suffices h1:e1 G=0 from e1.injective (h1.trans (map_zero e1).symm)
 have O:(e1 G).map (MvPolynomial.eval (fun i:Fin 0=>il i))=0:=by
  refine nM _ B fun b hb=> ?_
  rw[<-MvPolynomial.eval_eq_eval_mv_eval']
  have hv:Fin.cons ((b:K)) (fun i:Fin 0=>il i)=fun _:Fin 1=>(b:K):=by ext i;fin_cases i;rfl
  rw[hv];have Z:=gH (fun P=>Polynomial.coeff P d) (o b hb);simpa[Polynomial.coeff_map,G] using Z
 refine Polynomial.ext fun k=> ?_
 rw[aG];have Z:=gH (fun P=>Polynomial.coeff P k) O;simp only[Polynomial.coeff_map,aG] at Z
 refine MvPolynomial.ext _ _ fun m=> ?_
 rw[Subsingleton.elim m 0,mv_c0,<-MvPolynomial.constantCoeff_eq,<-Z,MvPolynomial.eval_eq',io 0]
 · simp;rfl
 · intro x _ hx;exact jf (Subsingleton.elim x 0) hx
 · intro h;simp[MvPolynomial.notMem_support_iff.mp h]
private def nO (K : Type*) [Field K] [CharZero K] (s : ℕ) :
 Polynomial K :=
 (lM K s).comp (X+C (s:K))
private lemma nP {K : Type*} [Field K] [CharZero K] (s n : ℕ) :
 (nO K s).eval (n:K)=((n+s).choose s:K):=by
 simp only[nO,eval_comp,eval_add,eval_X,eval_C]
 have h:(n:K)+(s:K)=(((n+s:ℕ):ℤ):K):=(by push_cast;ring);rw[h,lO,lG,d5]
private lemma nQ (K : Type*) [Field K] [CharZero K] (s : ℕ) :
 (nO K s).natDegree=s:=by
 unfold nO;rw[eP,lP,eQ,eo]
private lemma nR (K : Type*) [Field K] [CharZero K] (s : ℕ) :
 (nO K s).leadingCoeff=(s.factorial:K)⁻¹ :=by
 unfold nO;have h:(X+C (s:K)).leadingCoeff=1 :=(iE (s:K)).leadingCoeff
 rw[jp (by rw[jU];exact one_ne_zero),lQ,h,one_pow,eo]
private lemma nS (a b : ℕ) (o : b < a) (hb : 0 < b) :
 2*(Nat.card (mE ![a,b] 1):ℤ) =2*(a:ℤ)*b+2*a-(b:ℤ)^2-b+2:=by
 have h:=nj 1 a b o hb;simp only[dH,dI,zero_add,add_zero,dZ,Nat.choose_one_right,dV,bR] at h
 have hc2:2*((b+2).choose 2:ℤ)=((b:ℤ)+2)*((b:ℤ)+1):=by
  have hd:=lz (b+2) 2;simp only[dK,dL,Nat.factorial,Nat.succ_eq_add_one,bR,bS,dX,dV,dW] at hd
  linarith
 linarith
private lemma nT (a b : ℕ) (h : b < a) (hb : 0 < b) :
 (Nat.card (mE ![a,b] 1):ℤ) =(!![((2*a-b+2).choose 2:ℤ),((a-b+1).choose 1:ℤ);
   ((2*a-b).choose 1:ℤ),((0:ℕ).choose 0:ℤ)]).det:=by
 have hcl:=nS a b h hb;rw[dr];simp only[Nat.choose_one_right,dZ,dV,mul_one];set n:ℕ:=2*a-b
 have hn:(n:ℤ)=2*(a:ℤ)-b:=(by omega);have o:((a-b+1:ℕ):ℤ)=(a:ℤ)-b+1:=by omega
 have hc2:2*((n+2).choose 2:ℤ)=((n:ℤ)+2)*((n:ℤ)+1):=by
  have hd:=lz (n+2) 2;simp only[dK,dL,Nat.factorial,Nat.succ_eq_add_one,bR,bS,dX,dV,dW] at hd
  linarith
 apply Int.eq_of_mul_eq_mul_left (by omega:(2:ℤ)≠0)
 linear_combination hcl-hc2-((n:ℤ)+b+1)*hn+2*(n:ℤ)*o
private lemma nU (a b : ℕ) (o : b < a) (hb : 0 < b) :
 (Nat.card (mE ![a,b] 1):ℤ) =(!![ly (b:ℤ) 2,ly ((b:ℤ)+1) 1;
   ly ((b:ℤ)-(a:ℤ)-1) 1,ly 0 0]).det:=by
 have hcl:=nS a b o hb;rw[dr]
 have h00:2*ly (b:ℤ) 2=(b:ℤ)*((b:ℤ)-1):=by
  have O:=lL (K:=ℚ) (b:ℤ) 2;simp only[dK,dL,Nat.factorial,dW,dV,sub_zero,one_mul] at O
  have L:(2:ℚ)*(ly (b:ℤ) 2:ℚ)=(b:ℚ)*((b:ℚ)-1):=(by norm_num at O;linarith);exact_mod_cast L
 have h:∀z:ℤ,ly z 1=z:=fun z=>by unfold ly;simp
 rw[h,h,lF];apply Int.eq_of_mul_eq_mul_left (by omega:(2:ℤ)≠0);linear_combination hcl-h00
private lemma nV (L : lm → lm → ℝ) (k : lm → lm → ℕ) (ai : ∀ r : ℕ, (lM ℝ r).natDegree = r)
 (aj : ∀ d : ℕ, let f:=fun j => (lM ℝ (k 0 j)).comp (X + C (L 0 j))
  let g:=fun j => (lM ℝ (k 1 j)).comp (X + C (L 1 j))
  C ((f 0).coeff d) * g 1 - C ((f 1).coeff d) * g 0 = if d = 1 then X + 1
   else if d = 0 then C (-1 / 2 : ℝ) * X ^ 2 + C (-1 / 2 : ℝ) * X + 1 else 0) : False:=by
 let f:=fun j=>(lM ℝ (k 0 j)).comp (X+C (L 0 j));let g:=fun j=>(lM ℝ (k 1 j)).comp (X+C (L 1 j))
 have a4:∀(r:ℕ) (c:ℝ),((lM ℝ r).comp (X+C c)).natDegree=r:=fun r c=>by rw[eP,ai r,eQ,eo]
 let P1:Polynomial ℝ:=X+1;let P0:Polynomial ℝ:=C (-1/2:ℝ)*X^2 +C (-1/2:ℝ)*X+1
 have o:P1.coeff 2=0/\P1.coeff 1=1/\P0.coeff 2= -1/2/\P0.coeff 1= -1/2:=by
  refine⟨?_,?_,?_,?_⟩ <;> (simp only[P0,P1,cK,cI,cJ,
    coeff_X,Polynomial.coeff_one];norm_num)
 have c1:C ((f 0).coeff 1)*g 1-C ((f 1).coeff 1)*g 0=P1:=by simpa only[f,g,P1,if_true] using aj 1
 have c0:C ((f 0).coeff 0)*g 1-C ((f 1).coeff 0)*g 0=P0:=by
  simpa only[f,g,P0,zero_ne_one,if_false,if_true] using aj 0
 let O:ℝ:=(f 0).coeff 0*(f 1).coeff 1-(f 0).coeff 1*(f 1).coeff 0
 have ao:C O*g 1=C ((f 1).coeff 1)*P0 - C ((f 1).coeff 0)*P1:=by
  simp only[O,C_sub,C_mul];linear_combination C ((f 1).coeff 1)*c0-C ((f 1).coeff 0)*c1
 have a7:C O*g 0=C ((f 0).coeff 1)*P0 - C ((f 0).coeff 0)*P1:=by
  simp only[O,C_sub,C_mul];linear_combination C ((f 0).coeff 1)*c0-C ((f 0).coeff 0)*c1
 have cr1_2:O*(g 1).coeff 2= -1/2*(f 1).coeff 1:=by
  have:=gH (fun q=>q.coeff 2) ao;simp only[cL,cI,o] at this;linarith
 have cr0_2:O*(g 0).coeff 2= -1/2*(f 0).coeff 1:=by
  have:=gH (fun q=>q.coeff 2) a7;simp only[cL,cI,o] at this;linarith
 have ah:O≠0:=fun h0=>by
  rw[h0,zero_mul] at cr1_2 cr0_2;have a1:(f 1).coeff 1=0:=by linarith
  have a0:(f 0).coeff 1=0:=(by linarith);have:=gH (fun q=>q.coeff 1) c1
  simp only[cL,cI,a0,a1,zero_mul,sub_zero,o.2.1] at this;norm_num at this
 have ar:∀j,k 0 j≤1:=fun j=>by
  by_contra h;set d:=k 0 j
  have cd:C ((f 0).coeff d)*g 1-C ((f 1).coeff d)*g 0=0:=by
   have:=aj d;simp only[show d≠1 by omega,show d≠0 by omega,if_false] at this;exact this
  have hm:C ((f 0).coeff d)*(C O*g 1) - C ((f 1).coeff d)*(C O*g 0)=0:=by
   linear_combination C O*cd
  rw[ao,a7] at hm;have e2:=gH (fun q=>q.coeff 2) hm;have e1:=gH (fun q=>q.coeff 1) hm
  simp only[cL,cI,aG,o] at e1 e2;have aB:(f 0).coeff d=0:=gv ah
   (by dsimp only[O];linear_combination -2*(f 0).coeff 0*e2+(f 0).coeff 1*(e1-e2))
  have aA:(f 1).coeff d=0:=gv ah
   (by dsimp only[O];linear_combination -2*(f 1).coeff 0*e2+(f 1).coeff 1*(e1-e2))
  have aq:(f j).coeff d≠0:=by
   have hd:(f j).natDegree=d:=a4 d (L 0 j);rw[<-hd];exact gm fun hz=>by rw[hz,aC] at hd;omega
  exact aq (by fin_cases j;exacts [aB,aA])
 have a3:∀j,((f j).coeff 1=0/\(f j).coeff 0=1)\/(f j).coeff 1=1:=fun j=>by
  rcases (show k 0 j=0\/k 0 j=1 by have:=ar j;omega) with h|h
  · left;simp[f,h,lM,Polynomial.coeff_one]
  · right;simp[f,h,lM]
 have a5:∀j,((g j).coeff 2=0/\(g j).coeff 1=0) \/((g j).coeff 2=0/\(g j).coeff 1=1) \/
  ((g j).coeff 2=1/2/\∀x,(g j).eval x=(x+L 1 j)*(x+L 1 j-1)/2):=fun j=>by
  have hle:k 1 j≤2:=by
   rw[<-a4 (k 1 j) (L 1 j),<-gl ah]
   have ap:∀a b:ℝ,(C a*P0-C b*P1).natDegree≤2:=fun a b=>natDegree_le_iff_coeff_eq_zero.mpr
     fun n hn=>by simp only[P0,P1,cL,cK,cI,cJ,coeff_X,Polynomial.coeff_one,
      show n≠0 by omega,show n≠2 by omega,show 1≠n by omega,↓reduceIte];ring
   fin_cases j
   · change (C O*g 0).natDegree≤2;rw[a7];exact ap _ _
   · change (C O*g 1).natDegree≤2;rw[ao];exact ap _ _
  rcases (show k 1 j=0\/k 1 j=1\/k 1 j=2 by omega) with h|h|h
  · left;simp[g,h,lM,Polynomial.coeff_one]
  · right;left;simp[g,h,lM,coeff_X]
  · right;right
    have he:g j=C (1/2:ℝ)*X^2 +C (L 1 j-1/2)*X +C ((L 1 j^2-L 1 j)/2):=jL fun x=>by
     simp[g,h,lM,dK];ring
    refine⟨by rw[he];simp,fun x=>by
     rw[he];simp only[eval_add,eval_mul,cC,
      eval_C,eval_X];ring⟩
 have ak:=gH (fun q=>q.coeff 1) c1;have a6:=gH (fun q=>q.coeff 2) c1;simp only[cL,cI,o] at ak a6
 have al:=gH (fun q=>q.coeff 2) c0;simp only[cL,cI,o] at al
 rcases a3 0 with ⟨a1,a0⟩|a1<;>rcases a3 1 with ⟨b1,b0⟩|b1
 · rw[a1,b1] at ak;linarith
 · rcases a5 0 with ⟨Z,z1⟩|⟨Z,z1⟩|⟨Z,_⟩<;>rw[a1,b1] at ak a6<;>linarith
 · rcases a5 0 with ⟨Z,_⟩|⟨Z,_⟩|⟨_,an⟩
   · rw[a1,b1,Z] at a6;have am:(g 1).coeff 2=0:=(by linarith);rw[b0,Z,am] at al;linarith
   · rw[a1,b1,Z] at a6;have am:(g 1).coeff 2=0:=(by linarith);rw[b0,Z,am] at al;linarith
   · have av:g 1=P1:=by simpa only[a1,b1,map_one,map_zero,one_mul,zero_mul,sub_zero] using c1
     have em:=gH (Polynomial.eval (-1)) c0;simp only[av,b0,map_one,one_mul,P0,P1,cz,eval_add,
      eval_mul,cC,eval_C,eval_X,cG,an] at em
     have hsq:=sq_nonneg (2*L 1 0-3);have he:(2*L 1 0-3)^2=4*L 1 0^2-12*L 1 0+9:=by ring
     rw[he] at hsq;linarith
 · rcases a5 0 with ⟨Z,_⟩|⟨Z,_⟩|⟨Z,an⟩
   · rw[a1,Z] at cr0_2;linarith
   · rw[a1,Z] at cr0_2;linarith
   · rcases a5 1 with ⟨w2,_⟩|⟨w2,_⟩|⟨_,aD⟩
     · rw[b1,w2] at cr1_2;linarith
     · rw[b1,w2] at cr1_2;linarith
     · have a8:O= -1:=(by rw[a1,Z] at cr0_2;linarith);have d0:=gH (Polynomial.eval 0) c1
       have d1:=gH (Polynomial.eval 1) c1;have r0:=gH (Polynomial.eval (-1)) a7
       simp only[P0,P1,a1,b1,a8,cz,eval_add,
        eval_mul,cC,eval_C,eval_X,cG,an,aD] at d0 d1 r0
       have hd:L 1 1=L 1 0+1:=by linear_combination d1-d0
       have aw:L 1 0=1:=(by rw[hd] at d0;linarith);rw[aw] at r0;norm_num at r0
private lemma nW (m : ℕ) :
 (∃(o:lm->lm->ℝ) (k:lm->lm->ℕ),∀a b:ℕ,b < a->0 < b ->(Nat.card (mE ![a,b] m):ℝ) =
    Matrix.det fun i j:lm =>(lM ℝ (k i j)).eval ((![a,b] i:ℝ)+o i j)) ↔
 m=0:=by
 constructor
 · rintro⟨o,k,hk⟩;by_cases a5:2≤m
   · refine gZ (ny (l:=2) (m:=m) (ip 2) a5
      (fun i j x=>(((lM ℝ (k i j)).eval ((x:ℝ)+o i j):ℝ):ℂ)) ?_)
     intro h a3;have a0:=hk (h 0) (h 1) (a3.1 Fin.zero_lt_one) (a3.2 1)
     have O:(![h 0,h 1]:lm->ℕ)=h:=by ext i;fin_cases i<;>rfl
     rw[O] at a0;have hc:=gH (Complex.ofReal:ℝ->ℂ) a0
     rw[show (Matrix.det fun i j:lm =>(lM ℝ (k i j)).eval ((h i:ℝ)+o i j)) =
      (lM ℝ (k 0 0)).eval ((h 0:ℝ)+o 0 0) *(lM ℝ (k 1 1)).eval ((h 1:ℝ)+o 1 1) -
      (lM ℝ (k 0 1)).eval ((h 0:ℝ)+o 0 1) *(lM ℝ (k 1 0)).eval ((h 1:ℝ)+o 1 0) from iO _] at hc
     rw[show (Matrix.det fun i j:lm =>(((lM ℝ (k i j)).eval ((h i:ℝ)+o i j):ℝ):ℂ))= _ from iO _]
     simpa only[Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_mul] using hc
   rcases (show m=0\/m=1 by omega) with rfl|rfl
   · rfl
   · exfalso
     let f:lm->Polynomial ℝ:=fun j =>(lM ℝ (k 0 j)).comp (X+C (o 0 j))
     let g:lm->Polynomial ℝ:=fun j =>(lM ℝ (k 1 j)).comp (X+C (o 1 j))
     have Z:∀b:ℕ,1≤b ->f 0*C ((g 1).eval (b:ℝ))-f 1*C ((g 0).eval (b:ℝ)) =C ((b:ℝ)+1)*X +
        C (-((b:ℝ)^2)/2-(b:ℝ)/2+1):=by
      intro b hb;apply gu;refine nM _ (b+1) fun a ha=> ?_
      have a4:=hk a b (by omega) (by omega)
      have hcl:(2:ℝ)*(Nat.card (mE ![a,b] 1):ℝ) =2*(a:ℝ)*b+2*a-(b:ℝ)^2-b+2:=by
       exact_mod_cast nS a b (by omega) (by omega)
      rw[show (Matrix.det fun i j:lm =>(lM ℝ (k i j)).eval ((![a,b] i:ℝ)+o i j))= _ from
       iO _] at a4
      simp only[cons_val_zero,cons_val_one] at a4;simp only[f,g,cz,eval_mul,eval_add,
       eval_C,eval_X,eval_comp]
      linarith
     have L:∀d:ℕ,C ((f 0).coeff d)*g 1-C ((f 1).coeff d)*g 0 =if d=1 then X+1 else if d=0 then
        C (-1/2:ℝ)*X^2 +C (-1/2:ℝ)*X+1
       else 0:=by
      intro d;apply gu;refine nM _ 1 fun b hb=> ?_
      have hc:=gH (fun P=>Polynomial.coeff P d) (Z b hb)
      simp only[cL,Polynomial.coeff_mul_C,cK,cI,coeff_X,coeff_C,
       mul_ite,mul_one,mul_zero] at hc
      rcases eq_or_ne d 1 with rfl|h1
      · simp at hc ⊢;linarith
      · rcases eq_or_ne d 0 with rfl|h0
        · simp at hc ⊢;linarith
        · have a6:(1:ℕ)≠d:=h1.symm;have h0':(0:ℕ)≠d:=h0.symm;simp[h1,h0,a6] at hc ⊢;linarith
     exact nV o k (lP ℝ) L
 · rintro rfl;refine⟨!![0,0;0,1],!![0,0;1,1],fun a b _ _ => ?_⟩
   rw[mH];change _ =(of fun i j:lm=> _).det;rw[dp];simp[lM]
private def nX (m a b : ℕ) (i j : Fin (m + 3)) : ℕ :=
 let r:ℕ:=if i.1=0 then 1 else if i.1=1 then 0 else i.1
 if r=0 then
  if 1≤j.1 /\j.1≤m+1 then a+(j.1-1) else 0
 else
  if j.1=0 then b+(r-1) else 0
private def nY (m : ℕ) (i j : Fin (m + 3)) : ℕ :=
 let r:ℕ:=if i.1=0 then 1 else if i.1=1 then 0 else i.1
 if r=0 then
  if 1≤j.1 /\j.1≤m+1 then j.1-1 else 1
 else
  if j.1=0 then r-1
  else if r≤j.1 /\2∣(j.1-r) then 0 else 1
private lemma nZ (K : ℕ) (u v : Fin (K + 1) → ℤ) :
 let B:Matrix (Fin (K+2)) (Fin (K+2)) ℤ :=Fin.cases (Fin.cases 0 u) fun i=>Fin.cases (v i) fun j =>
   if i.1≤j.1 /\2∣j.1-i.1 then 1 else 0
 B.det= -∑s:Fin (K+1),u s *(v s-if h:s.1+2 < K+1 then v ⟨s.1+2,h⟩ else 0):=by
 intro B;let w:Fin (K+1)->ℤ:=fun s =>v s-if h:s.1+2 < K+1 then v ⟨s.1+2,h⟩ else 0
 let L:Matrix (Fin (K+2)) (Fin (K+2)) ℤ :=Fin.cases (Fin.cases 1 0) fun i=>Fin.cases 0 fun j =>
   if j.1=i.1 then 1 else if j.1=i.1+2 then -1 else 0
 let T:Matrix (Fin (K+2)) (Fin (K+2)) ℤ :=
  Fin.cases (Fin.cases 0 u) fun i=>Fin.cases (w i) fun j=>if i=j then 1 else 0
 let R:Matrix (Fin (K+2)) (Fin (K+2)) ℤ :=
  Fin.cases (Fin.cases 1 0) fun i=>Fin.cases (-w i) fun j=>if i=j then 1 else 0
 have hL:L.det=1:=by
  rw[jq (fun i j (Z:j < i)=>by
   refine Fin.cases (fun h=>jf h (Nat.not_lt_zero _)) (fun o=> ?_) i Z
   refine Fin.cases (fun _ =>rfl) (fun O h=> ?_) j
   have:O.1 < o.1:=Fin.succ_lt_succ_iff.mp h
   dsimp only[L,Fin.cases_succ];split_ifs<;>omega)]
  exact prod_eq_one fun i _ =>Fin.cases rfl (fun _ =>by simp[L]) i
 have hR:R.det=1:=by
  rw[R.det_of_isLowerTriangular (fun i j (Z:i < j)=>by
   refine Fin.cases (fun h=>Fin.cases (fun h0=>jf h0 (lt_irrefl 0)) (fun _ _ =>rfl) j h)
    (fun o=> ?_) i Z
   refine Fin.cases (fun h=>jf h (Nat.not_lt_zero _)) (fun O h=> ?_) j
   exact if_neg (Fin.ne_of_lt (Fin.succ_lt_succ_iff.mp h)))]
  exact prod_eq_one fun i _ =>Fin.cases rfl (fun _ =>by simp[R]) i
 have a0:∀(o:Fin (K+1)) (g:Fin (K+1)->ℤ),(∑k:Fin (K+1),
   (if k.1=o.1 then (1:ℤ) else if k.1=o.1+2 then -1 else 0)*g k) =
  g o-if h:o.1+2 < K+1 then g ⟨o.1+2,h⟩ else 0:=fun o g=>by
  by_cases h2:o.1+2 < K+1
  · let i2:Fin (K+1):=⟨o.1+2,h2⟩;have a3:i2≠o:=iD (by dsimp only[i2];omega)
    rw[<-add_sum_erase _ _ (gj o),<-add_sum_erase _ _ (mem_erase.mpr ⟨a3,gj i2⟩),
     sum_eq_zero fun k hk=>by
      obtain⟨n2,a5⟩:=mem_erase.mp hk;have n0:=(mem_erase.mp a5).1
      rw[if_neg (jG n0),if_neg fun h=>n2 (gI h),zero_mul]]
    dsimp only[i2];simp only[if_true,if_neg (by omega:o.1+2≠o.1),dif_pos h2];ring
  · rw[dif_neg h2,cs,io o (fun k _ hk=>by
     rw[if_neg (jG hk),if_neg (by omega),zero_mul])
     (fun h=>jf (gj _) h),if_pos rfl,en]
 have a7:L*B=T:=by
  ext i j;rw[dm,ky];refine Fin.cases (by simp[L,B,T]) (fun o=> ?_) i
  simp only[L,T,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
  refine Fin.cases (a0 o v) (fun O=> ?_) j
  simp only[B,Fin.cases_succ];rw[a0 o];by_cases h2:o.1+2 < K+1
  · rw[dif_pos h2];by_cases he:o=O
    · subst he;simp[show ¬o.1+2 ≤ o.1 by omega]
    · have:=jG he;rw[if_neg he];by_cases a4:o.1+2≤O.1
      · have hd:2∣O.1-o.1↔2∣O.1-(o.1+2) :=⟨fun⟨q,hq⟩=>⟨q-1,by omega⟩,fun⟨q,hq⟩=>⟨q+1,by omega⟩⟩
        simp only[show o.1≤O.1 by omega,a4,true_and,hd];split_ifs<;>ring
      · rw[if_neg fun⟨_,q,hq⟩=>by omega,if_neg fun⟨h,_⟩=>a4 h];rfl
  · rw[dif_neg h2,cs];by_cases he:o=O
    · subst he;simp
    · have:=jG he;have:=O.2;rw[if_neg he,if_neg fun⟨_,q,hq⟩=>by omega]
 have a6:(T*R).det= -∑s:Fin (K+1),u s*w s:=by
  rw[jq (fun i j (Z:j < i)=>by
   rw[mul_apply,ky];refine Fin.cases (fun h=>Fin.cases (fun h0=>jf h0 (lt_irrefl 0))
    (fun _ _ =>by simp[T,R]) i h) (fun O=> ?_) j Z
   refine Fin.cases (fun h=>jf h (Nat.not_lt_zero _)) (fun o h=> ?_) i
   have a3:o≠O:=Fin.ne_of_gt (Fin.succ_lt_succ_iff.mp h)
   simp[T,R,a3])]
  rw[Fin.prod_univ_succ,prod_eq_one fun i _ =>by
   rw[mul_apply,ky];simp[T,R]]
  rw[eo,dm,ky];simp[T,R]
 rwa[ag,hR,eo,<-a7,ag,hL,en] at a6
private lemma n1 (m a b : ℕ) (ao : b < a) (hb : 0 < b) :
 (Nat.card (mE ![a,b] m):ℤ) =Matrix.det fun i j:Fin (m+3) =>
   (((nX m a b i j).choose (nY m i j):ℕ):ℤ):=by
 let u:Fin (m+2)->ℤ:=fun s =>if s.1≤m then ((a+s.1).choose s.1:ℤ) else 0
 let v:Fin (m+2)->ℤ:=fun t=>((b+t.1).choose t.1:ℤ)
 let C:Matrix (Fin (m+2)) (Fin (m+2)) ℤ:=fun r c =>if r.1 ≤ c.1 /\2∣(c.1-r.1) then 1 else 0
 let B:Matrix (Fin (m+3)) (Fin (m+3)) ℤ:=fun i j =>if hi:i.1=0 then
   if hj:j.1=0 then 0 else u ⟨j.1-1,by omega⟩
  else
   if hj:j.1=0 then v ⟨i.1-1,by omega⟩
   else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩
 let σ:Equiv.Perm (Fin (m+3)):=jI ⟨0,by omega⟩ ⟨1,by omega⟩
 have ah:(of fun i j:Fin (m+3) =>(((nX m a b i j).choose (nY m i j):ℕ):ℤ)) =B.submatrix σ id:=by
  ext i j
  have ak:(σ i).1=if i.1=0 then 1 else if i.1=1 then 0 else i.1:=by
   by_cases h0:i=⟨0,by omega⟩
   · subst h0;simp[σ]
   · by_cases h1:i=⟨1,by omega⟩
     · subst h1;simp[σ]
     · have am:i.1≠0:=fun h=>h0 (gI h);have al:i.1≠1:=fun h=>h1 (gI h)
       rw[Equiv.swap_apply_of_ne_of_ne h0 h1];simp[am,al]
  change (((nX m a b i j).choose (nY m i j):ℕ):ℤ)=B (σ i) j;dsimp only[nX,nY,B,u,v,C]
  set r:ℕ:=if i.1=0 then 1 else if i.1=1 then 0 else i.1;have a6:(σ i).1=r:=ak;by_cases hr:r=0
  · simp only[a6,hr,↓reduceIte,↓reduceDIte];by_cases a7:j.1=0
    · simp[a7]
    · have an:1≤j.1:=(by omega);simp only[a7,↓reduceDIte,an,true_and];by_cases aj:j.1≤m+1
      · simp[aj,show j.1-1≤m by omega]
      · simp[aj,show ¬(j.1-1≤m) by omega]
  · simp only[a6,hr,↓reduceIte,↓reduceDIte];by_cases a7:j.1=0
    · simp[a7]
    · have a3:r-1≤j.1-1↔r≤j.1:=(by omega);have a0:j.1-1-(r-1)=j.1-r:=by omega
      simp only[a7,↓reduceIte,↓reduceDIte,a3,a0]
      split_ifs<;>simp
 have ai:(⟨0,by omega⟩:Fin (m+3))≠⟨1,by omega⟩:=iD Nat.zero_ne_one
 change (Nat.card (mE ![a,b] m):ℤ) =(of fun i j:Fin (m+3) =>
   ((nX m a b i j).choose (nY m i j):ℤ)).det
 rw[ah,Matrix.det_permute,Equiv.Perm.sign_swap ai]
 let w:Fin (m+2)->ℤ:=fun s =>v s-if hs:s.1+2 < m+2 then v ⟨s.1+2,hs⟩ else 0
 have a5:B.det= -∑s:Fin (m+2),u s*w s:=by
  have ap:B=Fin.cases (Fin.cases 0 u) fun i=>Fin.cases (v i) fun j =>
   if i.1≤j.1 /\2∣j.1-i.1 then (1:ℤ) else 0:=by
   ext i j;refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j<;>simp[B,C]
  rw[ap];exact nZ (m+1) u v
 rw[a5];push_cast;rw[cm,neg_neg,nj m a b ao hb,Fin.sum_univ_castSucc]
 have L:u (Fin.last (m+1))=0:=(by simp[u]);rw[L,zero_mul,eu]
 have O:(∑s:Fin (m+1),u s.castSucc*w s.castSucc) =
  ∑s:Fin (m+1),(if s.1≤m then ((a+s.1).choose s.1:ℤ) else 0) *(((b+s.1).choose s.1:ℤ) -
    if s.1+2 < m+2 then ((b+(s.1+2)).choose (s.1+2):ℤ) else 0) :=
  gF rfl fun s _ =>by dsimp only[u,w,v,Fin.val_castSucc];split_ifs<;>rfl
 rw[O,Fin.sum_univ_eq_sum_range (fun s =>(if s≤m then ((a+s).choose s:ℤ) else 0) *
   (((b+s).choose s:ℤ)-if s+2 < m+2 then ((b+(s+2)).choose (s+2):ℤ) else 0))
  (m+1)]
 rcases m with _|o
 · simp
 · have L:(fun s =>(if s ≤ o+1 then ((a+s).choose s:ℤ) else 0) *(((b+s).choose s:ℤ) -
      if s+2 < o+1+2 then ((b+(s+2)).choose (s+2):ℤ) else 0)) (o+1) =
    ((a+(o+1)).choose (o+1):ℤ)*((b+(o+1)).choose (o+1):ℤ):=by
    simp
   have a8:(∑x∈range (o+1),(if x ≤ o+1 then ((a+x).choose x:ℤ) else 0) *(((b+x).choose x:ℤ) -
      if x+2 < o+1+2 then ((b+(x+2)).choose (x+2):ℤ) else 0)) =
    (∑x∈range (o+1),((a+x).choose x:ℤ)*((b+x).choose x:ℤ)) -
    (∑x∈range (o+1),((a+x).choose x:ℤ)*((b+x+2).choose (x+2):ℤ)):=by
    rw[<-fv];refine gF rfl fun x hx=> ?_;have hx':=je hx
    simp only[show x ≤ o+1 by omega,show x+2 < o+1+2 by omega,↓reduceIte,mul_sub,Nat.add_assoc]
   have Z:(∑s∈range (o+1+1),(if s ≤ o+1 then ((a+s).choose s:ℤ) else 0) *(((b+s).choose s:ℤ) -
      if s+2 < o+1+2 then ((b+(s+2)).choose (s+2):ℤ) else 0)) =
    (∑x∈range (o+1),(((a+x).choose x:ℤ)*((b+x).choose x:ℤ) -
     ((a+x).choose x:ℤ)*((b+x+2).choose (x+2):ℤ))) +
    ((a+(o+1)).choose (o+1):ℤ)*((b+(o+1)).choose (o+1):ℤ):=by
    rw[dH,fv];exact congr_arg₂ (· + ·) a8 L
   rw[Z,fv,sum_range_succ (fun s=>((a+s).choose s:ℤ)*((b+s).choose s:ℤ)) (o+1)]
   have a4:(∑x∈range (o+1),((a+x).choose x:ℤ)*((b+x+2).choose (x+2):ℤ)) =
    ∑x∈range (o+1),((a+x).choose x:ℤ)*((b+(x+2)).choose (x+2):ℤ) :=
    gF rfl fun x _ =>by rw[Nat.add_assoc]
   rw[a4];ring
private lemma n3 (m K : ℕ) (u v : Fin K → ℕ → ℂ) (C : Matrix (Fin K) (Fin K) ℂ)
 (o : ∀ a b : ℕ, b < a → 0 < b → (Nat.card (mE ![a, b] m) : ℂ) =
   Matrix.det fun i j : Fin (K + 1) => if hi : i.1 = 0 then
     if hj : j.1 = 0 then 0 else u ⟨j.1 - 1, by omega⟩ a else
     if hj : j.1 = 0 then v ⟨i.1 - 1, by omega⟩ b else C ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩) :
 m+1≤K:=by
 rcases K with _|K
 · exfalso
   have a3:=o 2 1 (by omega) (by omega)
   rw[show (Matrix.det fun i j:Fin 1 =>
    if hi:i.1=0 then if hj:j.1=0 then (0:ℂ) else u ⟨j.1-1,by omega⟩ 2
    else if hj:j.1=0 then v ⟨i.1-1,by omega⟩ 1
    else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩)=0 by
    exact(Matrix.det_unique _).trans (by simp)] at a3
   exact gn (iG (mG ![2,1] m)) a3
 by_contra hlt;have O:K+1 < m+1:=by omega
 let Z:Fin (K+1)->Fin (K+1)->ℂ:=fun s r =>
  -(-1:ℂ)^(s.1+r.1)*(C.submatrix r.succAbove s.succAbove).det
 let g:Fin (K+1)->ℕ->ℂ:=fun s b=>∑r:Fin (K+1),Z s r*v r b
 exact(nw (t:=0) m il ⟨fun i=>il i,fun i=>il i⟩).2 (K+1) O ⟨u,g,fun a b a4 hb _ =>by
  have L:nk a b (il:Fin 0->ℕ)=![a,b]:=by ext i;fin_cases i<;>rfl
  rw[L,o a b a4 hb]
  change (of fun i j:Fin (K+2) =>if hi:i.1=0 then if hj:j.1=0 then (0:ℂ) else u ⟨j.1-1,by omega⟩ a
   else if hj:j.1=0 then v ⟨i.1-1,by omega⟩ b
   else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩).det= _
  rw[j4,ky];have h:(-1:ℂ)^(0:Fin (K+2)).1 *((of fun i j:Fin (K+2) =>
    if hi:i.1=0 then if hj:j.1=0 then (0:ℂ) else u ⟨j.1-1,by omega⟩ a
    else if hj:j.1=0 then v ⟨i.1-1,by omega⟩ b
    else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩) 0 0) *
   (((of fun i j:Fin (K+2) =>if hi:i.1=0 then if hj:j.1=0 then (0:ℂ) else u ⟨j.1-1,by omega⟩ a
    else if hj:j.1=0 then v ⟨i.1-1,by omega⟩ b
    else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩).submatrix
     fY ((0:Fin (K+2)).succAbove)).det)=0:=by simp
  rw[h,ev];refine gF rfl fun s _ => ?_
  simp only[of_apply,Fin.val_zero,↓reduceDIte,Fin.val_succ,Nat.succ_ne_zero,bm,Fin.eta]
  rw[j5];simp only[g,Z,fr];refine gF rfl fun r _ => ?_
  have h0:s.succ.succAbove 0=0:=gN s.succ 0 (Fin.succ_pos s)
  have a0:(((of fun i j:Fin (K+2) =>if hi:i.1=0 then if hj:j.1=0 then 0 else u ⟨j.1-1,by omega⟩ a
   else if hj:j.1=0 then v ⟨i.1-1,by omega⟩ b
   else C ⟨i.1-1,by omega⟩ ⟨j.1-1,by omega⟩).submatrix fY s.succ.succAbove).submatrix
   r.succAbove fY)=C.submatrix r.succAbove s.succAbove:=by
   ext p q;simp[Fin.succ_succAbove_succ]
  simp only[submatrix_apply,of_apply,Fin.val_succ,Nat.succ_ne_zero,↓reduceDIte,
   h0,Fin.val_zero,bm,Fin.eta]
  change (-1:ℂ)^(s.1+1)*u s a *((-1:ℂ)^r.1*v r b*((_:Matrix (Fin K) (Fin K) ℂ).det))= _
  rw[a0,cg,pow_add];ring⟩
private def n4 (i j : ℕ) : lm →₀ ℕ :=jS 0 i+jS 1 j
private lemma n5 {L o O Z : ℕ} (h : n4 L o = n4 O Z) :
 L=O/\o=Z:=by
 have h0:=Finsupp.ext_iff.mp h 0;have h1:=Finsupp.ext_iff.mp h 1
 have a4:(jS (1:lm) o) 0=0:=kp (iD (by omega));have a0:(jS (1:lm) Z) 0=0:=kp (iD (by omega))
 have a5:(jS (0:lm) L) 1=0:=kp (iD (by omega));have a3:(jS (0:lm) O) 1=0:=kp (iD (by omega))
 simp only[n4,Finsupp.coe_add,Pi.add_apply,Finsupp.single_eq_same,a4,a0,a5,a3,
  add_zero,zero_add] at h0 h1
 exact⟨h0,h1⟩
private lemma n6 (P Q : lg) (i j : ℕ) :
 (P.aeval (fW (0:lm))*Q.aeval (fW (1:lm))).coeff (n4 i j) = P.coeff i*Q.coeff j:=by
 have hM (a b:ℂ) (u v:ℕ) : (MvPolynomial.C a*MvPolynomial.monomial (Finsupp.single (0:lm) u) 1*
  (MvPolynomial.C b*MvPolynomial.monomial (Finsupp.single (1:lm) v) 1)).coeff (n4 i j) =
  if n4 u v=n4 i j then a*b else 0:=by
   rw[mul_mul_mul_comm,← MvPolynomial.C_mul,mv_mm,one_mul,db,dg];split_ifs <;> simp_all[n4]
 rw[cT,cT,fs];simp only[fr,eO,MvPolynomial.algebraMap_eq,dc,df,hM]
 by_cases Z:i < P.natDegree+1
 · rw[io i]
   · by_cases O:j < Q.natDegree+1
     · rw[io j]
       · exact if_pos rfl
       · intro v _ L;exact if_neg fun h=>L (n5 h).2
       · intro h;exact jf (gQ O) h
     · rw[gk (show Q.natDegree < j by omega),mul_zero]
       exact sum_eq_zero fun v L =>if_neg fun h=>O (by have:=(n5 h).2;have:=je L;omega)
   · intro u _ o;exact sum_eq_zero fun v _ =>if_neg fun h=>o (n5 h).1
   · intro h;exact jf (gQ Z) h
 · rw[gk (show P.natDegree < i by omega),zero_mul]
   exact sum_eq_zero fun u o=>sum_eq_zero fun v _ =>
    if_neg fun h=>Z (by have:=(n5 h).1;have:=je o;omega)
private lemma mh1_n7a {t : ℕ} (m : ℕ) (Z : Fin t → ℕ) (aS : mB Z) :
 let aO:ℕ->lf:=fun k=>((lM ℂ (m-k)).comp (X+C (((m-k:ℕ):ℂ)-1))).aeval (fW 0)
 let aN:ℕ->lf:=fun q=>((lM ℂ (m+1-q)).comp (X+C (((m+1-q:ℕ):ℂ)-1))).aeval (fW 1)
 let ah:lf:=∑k:Fin (m+1),∑q:Fin (m+2),fT ((nm m Z ⟨k.1,by omega⟩ q:ℚ):ℂ)*aO k.1*aN q.1
 ∀s:ℕ,s≤m ->let R:=m+1-s
 let C:=m+2-s;let M:Matrix (Fin R) (Fin C) ℂ:=fun i j =>ah.coeff (n4 (s+i.1) (s+j.1))
 ∀w:Fin R->ℂ,vecMul w M=0->w=0:=by
 intro aO aN ah s hs R C0 M w hw;let pA:ℕ->lg:=fun d =>(lM ℂ d).comp (X+C ((d:ℂ)-1))
 have am:∀c:ℂ,(X+C c).natDegree=1 :=fun c=>jU c
 have a6:∀d,(pA d).natDegree=d:=fun d=>by simp only[pA,eP,lP,am,mul_one]
 have al:∀d,(pA d).coeff d≠0:=fun d=>by
  have bX:(pA d).leadingCoeff=(d.factorial:ℂ)⁻¹ :=by
   dsimp only[pA];rw[jp (by rw[am];exact one_ne_zero),lQ,(iE _).leadingCoeff,one_pow,eo]
  rw[<-cP,a6 d] at bX;rw[bX];exact gW (gn (go d))
 let UA:Matrix (Fin R) (Fin R) ℂ:=fun i a=>(pA (s+a.1)).coeff (s+i.1)
 let UB:Matrix (Fin C0) (Fin C0) ℂ:=fun b j=>(pA (s+b.1)).coeff (s+j.1)
 let av:Matrix (Fin R) (Fin C0) ℂ:=fun a b =>
  ((nm m Z ⟨m-(s+a.1),by omega⟩ ⟨m+1-(s+b.1),by omega⟩:ℚ):ℂ)
 have bo:M=UA*av*UB:=by
  ext i j;simp only[M,ah,dc,eF,db,UA,UB,av];simp only[aO,aN,n6]
  let aF:Fin R ↪ Fin (m+1) :=⟨fun a=>⟨m-(s+a.1),by omega⟩,
    fun cQ cO h=>gI (by have:=gH Fin.val h;dsimp only at this;omega)⟩
  let aD:Fin C0 ↪ Fin (m+2) :=⟨fun b=>⟨m+1-(s+b.1),by omega⟩,
    fun cN cM h=>gI (by have:=gH Fin.val h;dsimp only at this;omega)⟩
  have be:∀(G:Fin (m+1)->ℂ),(∀k:Fin (m+1),m-s < k.1->G k=0) ->
   (∑k:Fin (m+1),G k)=∑a:Fin R,G (aF a):=by
   intro G hG;rw[<-sum_map univ aF];refine(sum_subset (subset_univ _) fun k _ ci=>hG k ?_).symm
   by_contra ck
   exact ci (mem_map.mpr ⟨⟨m-s-k.1,by omega⟩,gj _,gI (show m-(s+(m-s-k.1))=k.1 by omega)⟩)
  have bd:∀(G:Fin (m+2)->ℂ),(∀q:Fin (m+2),m+1-s < q.1->G q=0) ->
   (∑q:Fin (m+2),G q)=∑b:Fin C0,G (aD b):=by
   intro G hG;rw[<-sum_map univ aD];refine(sum_subset (subset_univ _) fun q _ ch=>hG q ?_).symm
   by_contra ck
   exact ch (mem_map.mpr ⟨⟨m+1-s-q.1,by omega⟩,gj _,gI (show m+1-(s+(m+1-s-q.1))=q.1 by omega)⟩)
  rw[be _ fun k hk=>sum_eq_zero fun q _ =>by
   change _ * ((pA (m-k.1)).coeff (s+i.1)*_)=0
   rw[gk (by rw[a6];omega),zero_mul,mul_zero]]
  change (∑k:Fin R,∑q:Fin (m+2),_)=∑b:Fin C0,(∑a:Fin R,UA i a*av a b)*UB b j
  simp_rw [sum_mul];conv_rhs=>rw[ft]
  refine gF rfl fun a _ => ?_
  rw[bd _ fun q hq=>by
   change _ * (_ * (pA (m+1-q.1)).coeff (s+j.1))=0
   rw[gk (show (pA (m+1-q.1)).natDegree < s+j.1 by rw[a6];omega),mul_zero,mul_zero]]
  refine gF rfl fun b _ => ?_
  have cv:m-(aF a).1=s+a.1:=by have:a.1 < R:=a.2;change m-(m-(s+a.1))=s+a.1;omega
  have ct:m+1-(aD b).1=s+b.1:=by have:b.1 < C0:=b.2;change m+1-(m+1-(s+b.1))=s+b.1;omega
  have aU:nm m Z ⟨(aF a).1,by omega⟩ (aD b) =
   nm m Z ⟨m-(s+a.1),by omega⟩ ⟨m+1-(s+b.1),by omega⟩:=rfl
  change ((nm m Z ⟨(aF a).1,by omega⟩ (aD b):ℚ):ℂ) *
   ((pA (m-(aF a).1)).coeff (s+i.1)*(pA (m+1-(aD b).1)).coeff (s+j.1)) =UA i a*av a b*UB b j
  rw[aU,cv,ct];dsimp only[UA,UB,av];ring
 have aX:UA.det≠0:=by
  have c9:UA.BlockTriangular id:=fun i a co =>gk (by rw[a6];have:a.1 < i.1:=co;omega);rw[jq c9]
  exact prod_ne_zero_iff.mpr fun i _ =>al (s+i.1)
 have aW:UB.det≠0:=by
  have cj:UB.BlockTriangular OrderDual.toDual:=fun b j cr =>gk (by rw[a6];have:b.1 < j.1:=cr;omega)
  rw[j9 UB cj];exact prod_ne_zero_iff.mpr fun j _ =>al (s+j.1)
 rw[bo] at hw
 have c8:vecMul (vecMul w UA) av=0:=by
  have aL:=gH (fun x=>vecMul x UB⁻¹) hw;have bM:IsUnit UB.det:=iy aW
  rw[az,eX,ax,jo UB bM,au,<-eX] at aL;exact aL
 have c7:vecMul w UA=0:=by
  let u':=vecMul w UA;let ao:Fin R->Fin R:=fun k=>⟨m-s-k.1,by omega⟩
  let bp:Fin R->ℂ:=fun k=>u' (ao k)
  have bC:∀j:Fin C0,(∑k:Fin R,bp k *((nm m Z ⟨k.1,by omega⟩ ⟨j.1,by omega⟩:ℚ):ℂ))=0:=by
   intro j;have hc:=ir c8 ⟨m+1-s-j.1,by omega⟩
   simp only[vecMul,dotProduct,Pi.zero_apply,av] at hc;rw[<-hc];refine Fintype.sum_equiv
    {toFun:=ao
     invFun:=ao
     left_inv:=fun k=>gI (by dsimp[ao];omega)
     right_inv:=fun k=>gI (by dsimp[ao];omega) } _ _ fun k=> ?_
   dsimp only[bp,Equiv.coe_fn_mk,ao];congr 3<;>exact gI (by dsimp only;omega)
  have ca:bp=0:=nr m R (by omega) (by omega) Z aS bp fun j=>bC ⟨j.1,by omega⟩
  ext a;have:=ir ca ⟨m-s-a.1,by omega⟩
  simpa only[bp,ao,Pi.zero_apply,show (⟨m-s-(m-s-a.1),by omega⟩:Fin R)=a
   from gI (by dsimp only;omega)] using this
 have aL:=gH (fun x=>vecMul x UA⁻¹) c7;rw[az,eX,jo UA (iy aX),ay] at aL;exact aL
private lemma n7 {l m : ℕ} (hl : 2 ≤ l) (hm : 6 * ((l + 1) / 2) ≤ m + 5)
 (f : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → lg)
 (α β : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → ℂ) (ce : ∀ aj : Fin l → ℕ, mB aj →
  let A : Matrix (Fin (2 * ((l + 1) / 2))) (Fin (2 * ((l + 1) / 2))) ℂ:=fun i j =>
   if i < j then (f i j).eval (α i j * (nh aj i : ℂ) + β i j * (nh aj j : ℂ)) else if j < i then
    -(f j i).eval (α j i * (nh aj j : ℂ) + β j i * (nh aj i : ℂ)) else 0
  (Nat.card (mE aj m) : ℂ) = mJ A) :
 False:=by
 let r:ℕ:=(l+1)/2;have hr_def:r=(l+1)/2:=rfl;have hr1:1 ≤ r:=(by omega);set t:ℕ:=l-2
 have ap:l=t+2:=by omega
 let Z:Fin t->ℕ:=fun i=>t-i.1
 have aS:mB Z :=⟨fun i j ba=>by have:i.1 < j.1:=ba;dsimp only[Z];omega,
   fun i=>by have:=i.2;dsimp only[Z];omega⟩
 let aO:ℕ->lf:=fun k =>((lM ℂ (m-k)).comp (X+C (((m-k:ℕ):ℂ)-1))).aeval (fW 0)
 let aN:ℕ->lf:=fun q =>((lM ℂ (m+1-q)).comp (X+C (((m+1-q:ℕ):ℂ)-1))).aeval (fW 1)
 let ah:lf :=∑k:Fin (m+1),∑q:Fin (m+2),fT ((nm m Z ⟨k.1,by omega⟩ q:ℚ):ℂ)*aO k.1*aN q.1
 have ar:∀a b:ℕ,t+1≤b->b+1≤a ->MvPolynomial.eval ![(a:ℂ),(b:ℂ)] ah =
   (Nat.card (mE (nk a b Z) m):ℂ):=by
  intro a b hb ha
  have bx:=gH (Rat.cast (K:=ℂ)) (np m Z aS a b (by omega) (by omega)
    (fun i=>by dsimp only[Z];omega))
  rw[Rat.cast_natCast] at bx
  rw[bx];simp only[ah,map_sum,map_mul,j1,Rat.cast_sum,Rat.cast_mul,
   Rat.cast_natCast]
  refine gF rfl fun k _ =>gF rfl fun q _ => ?_
  have cw:(aO k.1).eval ![(a:ℂ),(b:ℂ)] =(((a-1+(m-k.1)).choose (m-k.1):ℕ):ℂ):=by
   have bg:∀P:lg,MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (P.aeval (fW (0:lm))) =P.eval (a:ℂ):=fun P=>by
    rw[aeval_def,eval₂_eq_sum_range];simp[cW]
   rw[bg];simp only[eval_comp,eval_add,eval_X,eval_C]
   have hc:(a:ℂ)+(((m-k.1:ℕ):ℂ)-1) =(((a-1+(m-k.1):ℕ):ℤ):ℂ):=by
    have bi:1≤a:=(by omega);rw[d5,bR,Nat.cast_sub bi,dV];ring
   rw[hc,lO,lG,d5]
  have cu:(aN q.1).eval ![(a:ℂ),(b:ℂ)] =(((b-1+(m+1-q.1)).choose (m+1-q.1):ℕ):ℂ):=by
   have bg:∀P:lg,MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (P.aeval (fW (1:lm))) =P.eval (b:ℂ):=fun P=>by
    rw[aeval_def,eval₂_eq_sum_range];simp[cW]
   rw[bg];simp only[eval_comp,eval_add,eval_X,eval_C]
   have hc:(b:ℂ)+(((m+1-q.1:ℕ):ℂ)-1) =(((b-1+(m+1-q.1):ℕ):ℤ):ℂ):=by
    have bf:1≤b:=(by omega);rw[d5,bR,Nat.cast_sub bf,dV];ring
   rw[hc,lO,lG,d5]
  change _ * MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (aO k.1) *
   MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (aN q.1)= _
  rw[cw,cu];ring
 have a3:∀i j:ℕ,m < i->ah.coeff (n4 i j)=0:=by
  intro i j hi;simp only[ah,dc,eF,db];refine sum_eq_zero fun k _ =>sum_eq_zero fun q _ => ?_
  rw[n6];have hd:((lM ℂ (m-k.1)).comp (X+C (((m-k.1:ℕ):ℂ)-1))).natDegree=m-k.1:=by rw[eP,lP,eQ,eo]
  rw[gk (by omega),zero_mul,mul_zero]
 have aV:∃(g:lg) (a0 b0:ℂ) (u v:Fin (2*r-2)->lg),ah=g.aeval (fT a0*fW 0 +fT b0*fW 1) +
   ∑p:Fin (2*r-2),(u p).aeval (fW 0)*(v p).aeval (fW 1):=by
  rcases r.eq_zero_or_pos with hr0|_
  · omega
  obtain⟨r',hr'⟩:∃r',r=r'+1:=Nat.exists_eq_succ_of_ne_zero (by omega);let i0:Fin (2*r):=⟨0,by omega⟩
  let i1:Fin (2*r):=⟨1,by omega⟩;let L:Fin (2*r')->Fin (2*r):=fun p=>⟨p.1+2,by omega⟩
  let a4:Fin (2*r')->ℂ:=fun p =>if hp:p.1 < t then ((Z ⟨p.1,hp⟩:ℕ):ℂ) else 0
  let a7:Matrix (Fin (2*r')) (Fin (2*r')) ℂ:=fun p q =>if L p < L q then (f (L p) (L q)).eval
    (α (L p) (L q)*a4 p+β (L p) (L q)*a4 q)
   else if L q < L p then -(f (L q) (L p)).eval
    (α (L q) (L p)*a4 q+β (L q) (L p)*a4 p)
   else 0
  let c0:ℂ:=mJ a7;let g:lg:=C c0*f i0 i1
  let a5:Fin (2*r')->lg:=fun p =>(f i0 (L p)).comp (C (α i0 (L p))*X +C (β i0 (L p)*a4 p))
  let aw:Fin (2*r')->lg:=fun q =>(f i1 (L q)).comp (C (α i1 (L q))*X +C (β i1 (L q)*a4 q))
  let a8:Fin (2*r')->lg:=fun p =>match r' with
   | 0=>il p
   | b5+1 =>
    let p':Fin ((2*b5+1)+1):=p.cast (by omega)
    ∑q:Fin (2*b5+1),C ((-1:ℂ)^(p'.1+1+q.1) *mJ (a7.submatrix
       (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega))
       (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega)))) *
      aw ((p'.succAbove q).cast (by omega))
  have ai:2*r-2=2*r':=by omega
  refine⟨g,α i0 i1,β i0 i1,fun p=>a5 (p.cast ai),fun p=>a8 (p.cast ai),?_⟩
  apply gu
  refine nN _ (t+1) 1 fun a b hb ha=> ?_
  rw[map_sub,sub_eq_zero,ar a b hb ha];let aj:Fin l->ℕ:=fun i=>nk a b Z (i.cast ap)
  have bL:mB aj:=by
   refine⟨fun i j ba=> ?_,fun i=> ?_⟩
   · have b9:mB (nk a b Z) :=nl aS (by omega) (by omega) (fun k=>by dsimp only[Z];omega)
     exact b9.1 (jc ba)
   · have b9:mB (nk a b Z) :=nl aS (by omega) (by omega) (fun k=>by dsimp only[Z];omega)
     exact b9.2 _
  have aM:Nat.card (mE (nk a b Z) m)=Nat.card (mE aj m):=by
   have aq:∀{b8 b6:ℕ} (he:b8=b6) (mu:Fin b8->ℕ),
    Nat.card (mE mu m)=Nat.card (mE (fun i:Fin b6=>mu (i.cast he.symm)) m):=by
    intro b8 b6 he mu;subst he;rfl
   exact aq ap.symm (nk a b Z)
  rw[aM];have aA:=ce aj bL;dsimp only at aA;rw[aA]
  have aZ:(nh aj i0:ℂ)=(a:ℂ):=by simp[nh,i0,show 0 < l by omega,aj,nk]
  have aY:(nh aj i1:ℂ)=(b:ℂ):=by
   have cB:nk a b Z (f0 ap ⟨1,by omega⟩)=b:=rfl;simp[nh,i1,show 1 < l by omega,aj,cB]
  have aB:∀p:Fin (2*r'),(nh aj (L p):ℂ)=a4 p:=by
   intro p;simp only[nh,L,a4];by_cases hp:p.1 < t
   · have bH:p.1+2 < l:=(by omega);simp[hp,bH,aj,nk]
   · have bH:¬(p.1+2 < l):=(by omega);simp[hp,bH]
  let A:Matrix (Fin (2*r)) (Fin (2*r)) ℂ:=fun i j =>
   if i < j then (f i j).eval (α i j*(nh aj i:ℂ)+β i j*(nh aj j:ℂ))
   else if j < i then
    -(f j i).eval (α j i*(nh aj j:ℂ)+β j i*(nh aj i:ℂ))
   else 0
  have aJ:mJ A =c0*A i0 i1 +∑p:Fin (2*r'),(a5 p).eval (a:ℂ)*(a8 p).eval (b:ℂ):=by
   have aK:∀{bq aP:ℕ} (hn:bq=aP) (B:Matrix (Fin (2*aP)) (Fin (2*aP)) ℂ),
    mJ (B.submatrix (f0 (gH (2 * ·) hn)) (f0 (gH (2 * ·) hn)))=mJ B:=by
    intro bq aP hn B;subst hn;rfl
   let A':Matrix (Fin (2*(r'+1))) (Fin (2*(r'+1))) ℂ :=A.submatrix (f0 (gH (2 * ·) hr'.symm))
     (f0 (gH (2 * ·) hr'.symm))
   have bT:mJ A=mJ A':=(aK hr'.symm A).symm;rw[bT]
   change (∑j:Fin (2*r'+1),(-1:ℂ)^j.1*A' 0 j.succ *
    mJ (A'.submatrix (fY∘j.succAbove) (fY∘j.succAbove)))= _
   rw[ky];have cb:(-1:ℂ)^(0:Fin (2*r'+1)).1*A' 0 (0:Fin (2*r'+1)).succ *
    mJ (A'.submatrix (fY∘(0:Fin (2*r'+1)).succAbove) (fY∘(0:Fin (2*r'+1)).succAbove))=c0*A i0 i1:=by
    have bE:A'.submatrix (fY∘(0:Fin (2*r'+1)).succAbove) (fY∘(0:Fin (2*r'+1)).succAbove)=a7:=by
     ext p q
     have hp:f0 (gH (2 * ·) hr'.symm) (((0:Fin (2*r'+1)).succAbove p).succ)=L p :=gI (by dsimp[L])
     have hq:f0 (gH (2 * ·) hr'.symm) (((0:Fin (2*r'+1)).succAbove q).succ)=L q :=gI (by dsimp[L])
     change A (f0 _ (((0:Fin (2*r'+1)).succAbove p).succ))
      (f0 _ (((0:Fin (2*r'+1)).succAbove q).succ))=a7 p q
     rw[hp,hq];simp only[A,a7,aB]
    rw[bE,Fin.val_zero,pow_zero,en];have bj:A' 0 (0:Fin (2*r'+1)).succ=A i0 i1:=rfl;rw[bj,eG]
   rw[cb];congr 1;refine gF rfl fun p _ => ?_
   have br:A' 0 p.succ.succ=(a5 p).eval (a:ℂ):=by
    have cF:f0 (gH (2 * ·) hr'.symm) (0:Fin (2*(r'+1)))=i0:=rfl
    have cf:f0 (gH (2 * ·) hr'.symm) p.succ.succ=L p :=gI (by dsimp[L])
    have bK:i0 < L p:=jc (show 0 < p.1+2 by omega)
    change A (f0 (gH (2 * ·) hr'.symm) 0) (f0 (gH (2 * ·) hr'.symm) p.succ.succ)=(a5 p).eval (a:ℂ)
    rw[cF,cf];simp only[A,bK,↓reduceIte,aZ,aB,a5,eval_comp,
     eval_add,eval_mul,eval_C,eval_X]
   rw[br];rcases r' with _|b5
   · exact il p
   · change (-1:ℂ)^p.succ.1*(a5 p).eval (a:ℂ) *(∑q:Fin (2*b5+1),(-1:ℂ)^q.1 *
       (A'.submatrix (fY∘p.succ.succAbove) (fY∘p.succ.succAbove)) 0 q.succ *
       mJ ((A'.submatrix (fY∘p.succ.succAbove) (fY∘p.succ.succAbove)).submatrix (fY∘q.succAbove)
        (fY∘q.succAbove)))= _
     let p':Fin ((2*b5+1)+1):=p.cast (by omega)
     have aR:(a8 p).eval (b:ℂ)=∑q:Fin (2*b5+1),(-1:ℂ)^(p'.1+1+q.1) *mJ (a7.submatrix
        (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega))
        (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega))) *
       (aw ((p'.succAbove q).cast (by omega))).eval (b:ℂ):=by
      simp[a8,p',Polynomial.eval_finsetSum]
     rw[aR,fr,fr];refine gF rfl fun q _ => ?_
     have cD:f0 (gH (2 * ·) hr'.symm) (p.succ.succAbove 0).succ=i1 :=gI (by
       have cE:p.succ.succAbove 0=0 :=gN p.succ 0 (Fin.succ_pos p)
       rw[cE];rfl)
     have aI:∀{k:ℕ} (u:Fin (k+1)) (v:Fin k),
      (u.succAbove v).1=if v.1 < u.1 then v.1 else v.1+1:=fun u v=>by
      by_cases h:v.castSucc < u
      · rw[gN u v h];exact(if_pos h).symm
      · rw[gO u v (le_of_not_gt h)];exact(if_neg h).symm
     have cA:f0 (gH (2 * ·) hr'.symm) (p.succ.succAbove q.succ).succ =
      L ((p'.succAbove q).cast (by omega)):=by
      ext;simp only[Fin.val_cast,Fin.val_succ,L,aI,p']
      split_ifs<;>omega
     have bJ:i1 < L ((p'.succAbove q).cast (by omega)) :=jc (by dsimp[i1,L];omega)
     have bz:(A'.submatrix (fY∘p.succ.succAbove) (fY∘p.succ.succAbove)) 0 q.succ =
      (aw ((p'.succAbove q).cast (by omega))).eval (b:ℂ):=by
      change A (f0 _ (p.succ.succAbove 0).succ) (f0 _ (p.succ.succAbove q.succ).succ)= _;rw[cD,cA]
      simp only[A,bJ,↓reduceIte,aY,aB,aw,eval_comp,
       eval_add,eval_mul,eval_C,eval_X]
     have bu:(A'.submatrix (fY∘p.succ.succAbove) (fY∘p.succ.succAbove)).submatrix (fY∘q.succAbove)
      (fY∘q.succAbove) =a7.submatrix (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega))
       (fun x=>(p'.succAbove (q.succAbove x)).cast (by omega)):=by
      ext x y
      have bU:∀z:Fin (2*b5),f0 (gH (2 * ·) hr'.symm) (p.succ.succAbove (q.succAbove z).succ).succ =
       L ((p'.succAbove (q.succAbove z)).cast (by omega)):=fun z=>by
       ext;simp only[Fin.val_cast,Fin.val_succ,L,aI,p']
       split_ifs<;>omega
      change A (f0 (gH (2 * ·) hr'.symm) (p.succ.succAbove (q.succAbove x).succ).succ)
       (f0 (gH (2 * ·) hr'.symm) (p.succ.succAbove (q.succAbove y).succ).succ) =
       a7 ((p'.succAbove (q.succAbove x)).cast (by omega))
        ((p'.succAbove (q.succAbove y)).cast (by omega))
      rw[bU x,bU y];simp only[A,a7,aB]
     have cd:p'.1=p.1:=rfl;rw[bz,bu,cd,Fin.val_succ,pow_add,pow_add];ring
  refine aJ.trans ?_
  have b4:∀(P:lg) (Q:lf),MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (P.aeval Q) =
    P.eval (MvPolynomial.eval ![(a:ℂ),(b:ℂ)] Q):=fun P Q=>by
   rw[aeval_def,eval₂_eq_sum_range,cW];simp[map_sum]
  have bj:c0*A i0 i1=MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (g.aeval (fT (α i0 i1)*fW 0 +
    fT (β i0 i1)*fW 1)):=by
   have bw:i0 < i1:=jc (by omega)
   simp only[A,bw,↓reduceIte,aZ,aY,g,b4,
    eval_C,map_add,map_mul,j1,j2,
    cons_val_zero,cons_val_one]
  have aT:(∑p:Fin (2*r'),(a5 p).eval (a:ℂ)*(a8 p).eval (b:ℂ)) =
   MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (∑p:Fin (2*r-2),(a5 (p.cast ai)).aeval (fW 0) *
     (a8 (p.cast ai)).aeval (fW 1)):=by
   have hc:(∑p:Fin (2*r-2),(a5 (p.cast ai)).eval (a:ℂ)*(a8 (p.cast ai)).eval (b:ℂ)) =
    ∑p:Fin (2*r'),(a5 p).eval (a:ℂ)*(a8 p).eval (b:ℂ) :=
    Fintype.sum_equiv (Fin.castOrderIso ai).toEquiv _ _ fun _ =>rfl
   rw[<-hc,map_sum];exact gF rfl fun p _ =>by simp[b4]
  rw[bj,aT,<-ef]
 obtain⟨g,a0,b0,u,v,an⟩:=aV
 have o:∀i j:ℕ,(g.aeval (fT a0*fW 0 +fT b0*fW 1)).coeff (n4 i j) =
  g.coeff (i+j)*((i+j).choose i:ℂ)*a0^i*b0^j:=by
  intro i j;rw[cT];simp only[eO,MvPolynomial.algebraMap_eq,dc,db]
  have bG:∀n:ℕ,((fT a0*fW 0+fT b0*fW 1)^n).coeff (n4 i j) =
   if n=i+j then ((i+j).choose i:ℂ)*a0^i*b0^j else 0:=by
   intro n;rw[add_pow];simp only[mul_pow,<-MvPolynomial.C_pow,dc]
   rw[gF rfl fun k _ =>by
    rw[show MvPolynomial.C (a0^k)*fW 0^k*(MvPolynomial.C (b0^(n-k))*fW 1^(n-k))*
     (n.choose k:lf)=MvPolynomial.C ((n.choose k:ℂ)*a0^k*b0^(n-k))*(fW 0^k*fW 1^(n-k)) by
      simp only[map_mul,map_natCast];ring,db,df,df,mv_mm,en,dg]]
   have bv:∀k:ℕ,(if jS (0:lm) k+jS (1:lm) (n-k)=n4 i j
     then (1:ℂ) else 0)=if k=i/\n-k=j then 1 else 0:=fun k=>by
    refine if_congr ⟨fun h=> ?_,?_⟩ rfl rfl
    · exact n5 h
    · rintro⟨rfl,rfl⟩;rfl
   rw[gF rfl fun k _ =>by rw[bv k]];by_cases hn:n=i+j
   · subst hn;rw[if_pos rfl,io i]
     · simp[eF,mul_left_comm]
     · intro k _ cl;simp[cl]
     · intro h;exact jf (gQ (by omega)) h
   · rw[if_neg hn];refine sum_eq_zero fun k hk=> ?_
     have hk':=je hk;rw[if_neg (by rintro⟨rfl,rfl⟩;omega),mul_zero]
  simp_rw [bG,mul_ite,mul_zero]
  by_cases ba:i+j < g.natDegree+1
  · rw[io (i+j)]
    · simp[eF]
    · intro n _ hn;simp[hn]
    · intro h;exact jf (gQ ba) h
  · rw[gk (by omega),zero_mul,zero_mul,zero_mul]
    exact sum_eq_zero fun n hn=>if_neg (by have:=je hn;omega)
 have O:=mh1_n7a m Z aS
 by_cases bF:r=1
 · have hm1:1≤m:=by omega
   have bt:(∑p:Fin (2*r-2),(u p).aeval (fW (0:lm))*(v p).aeval (fW 1))=0 :=
    sum_eq_zero fun p=>il (p.cast (by omega))
   rw[bt,eu] at an;by_cases bB:a0=0
   · have ak:∀j:lm,ah.coeff (n4 (m+0) (m+j.1))=0:=fun j=>by
      rw[an,o,bB,zero_pow (by omega),mul_zero,zero_mul]
     have hw:=O m (ip m) (fun _ =>1) (by
      ext j;simp only[vecMul,dotProduct,Pi.zero_apply,one_mul]
      rw[io ⟨0,by omega⟩ (fun x _ hx=>False.elim (hx (Fin.ext (by omega))))
       fun h=>False.elim (h (gj _))];exact ak ⟨j.1,by omega⟩)
     exact one_ne_zero (ir hw ⟨0,by omega⟩)
   · by_cases bN:b0=0
     · have ak:∀j:lm,ah.coeff (n4 (m+0) (m+j.1))=0 :=
        fun j=>by rw[an,o,bN,zero_pow (by omega),mul_zero]
       have hw:=O m (ip m) (fun _ =>1) (by
        ext j;simp only[vecMul,dotProduct,Pi.zero_apply,one_mul]
        rw[io ⟨0,by omega⟩ (fun x _ hx=>False.elim (hx (Fin.ext (by omega))))
         fun h=>False.elim (h (gj _))];exact ak ⟨j.1,by omega⟩)
       exact one_ne_zero (ir hw ⟨0,by omega⟩)
     · have bA:g.natDegree≤m:=by
        by_contra c3;have hc:=a3 g.natDegree 0 (by omega)
        rw[an,o,eu,Nat.choose_self,dV,eo,pow_zero,eo] at hc;have bb:g≠0:=fun h0=>by simp[h0] at c3
        exact gq (gm bb) (gr _ bB) hc
       have ak:∀j:lm,ah.coeff (n4 (m+0) (m+j.1))=0 :=fun j=>by
         rw[an,o,gk (by omega),zero_mul,zero_mul,zero_mul]
       have hw:=O m (ip m) (fun _ =>1) (by
        ext j;simp only[vecMul,dotProduct,Pi.zero_apply,one_mul]
        rw[io ⟨0,by omega⟩ (fun x _ hx=>False.elim (hx (Fin.ext (by omega))))
         fun h=>False.elim (h (gj _))];exact ak ⟨j.1,by omega⟩)
       exact one_ne_zero (ir hw ⟨0,by omega⟩)
 have hr2:2 ≤ r:=(by omega);by_cases bh:a0=0\/b0=0
 · have bc:∀(i:Fin (m+1-1)) (j:Fin (m+2-1)),ah.coeff (n4 (1+i.1) (1+j.1)) =
    ∑p:Fin (2*r-2),(u p).coeff (1+i.1)*(v p).coeff (1+j.1):=by
    intro i j;rw[an,mv_ca,o,dc]
    have hz:g.coeff (1+i.1+(1+j.1))*((1+i.1+(1+j.1)).choose (1+i.1):ℂ) *a0^(1+i.1)*b0^(1+j.1)=0:=by
     rcases bh with rfl|rfl
     · rw[zero_pow (show 1+i.1≠0 by omega)];ring
     · rw[zero_pow (show 1+j.1≠0 by omega)];ring
    rw[hz,ev];exact gF rfl fun p _ =>n6 (u p) (v p) (1+i.1) (1+j.1)
   have bY:=nv _ (O 1 (by omega)) (fun p i=>(u p).coeff (1+i.1)) (fun p j=>(v p).coeff (1+j.1)) bc
   omega
 · have bB:a0≠0:=fun h=>bh (gh h);have bN:b0≠0:=fun h=>bh (gi h);set d:ℕ:=g.natDegree
   have bA:d≤m+2*r-2:=by
    by_contra c3;have cp:m+2*r-1≤d:=by omega
    have bb:g≠0:=fun h0=>by have hd0:d=0:=(by simp[d,h0]);omega
    let T:Matrix (Fin (2*r-1)) (Fin (2*r-1)) ℂ:=fun i j =>
      (g.aeval (fT a0*fW 0 +fT b0*fW 1)).coeff (n4 (d-i.1) j.1)
    have bn:T.det≠0:=by
     have bI:T.BlockTriangular OrderDual.toDual:=fun i j ba=>by
      have cn:i.1 < j.1:=ba;dsimp only[T];rw[o,gk (by omega),zero_mul,zero_mul,zero_mul]
     rw[j9 T bI];refine prod_ne_zero_iff.mpr fun i _ => ?_
     dsimp only[T];rw[o];have bO:d-i.1+i.1=d:=(by omega);rw[bO]
     have cq:(d.choose (d-i.1):ℂ)≠0 :=gn (iG (Nat.choose_pos (by omega)))
     exact gq (gq (gq (gm bb) cq) (gr _ bB)) (gr _ bN)
    have bk:∀w:Fin (2*r-1)->ℂ,vecMul w T=0->w=0:=fun w hw=>by
     have bW:=gH (fun x=>vecMul x T⁻¹) hw;rw[az,eX,jo T (iy bn),ay] at bW;exact bW
    have bl:∀i j:Fin (2*r-1),T i j =∑p:Fin (2*r-2),(-(u p).coeff (d-i.1))*(v p).coeff j.1:=by
     intro i j;have hz:=a3 (d-i.1) j.1 (by omega);rw[an,mv_ca,dc] at hz
     have bD:(∑p:Fin (2*r-2),(-(u p).coeff (d-i.1))*(v p).coeff j.1) =
      -∑p:Fin (2*r-2),
       ((u p).aeval (fW 0)*(v p).aeval (fW 1)).coeff (n4 (d-i.1) j.1):=by
      rw[<-k9];exact gF rfl fun p _ =>by rw[n6];ring
     rw[bD];dsimp only[T];exact eq_neg_of_add_eq_zero_left hz
    have bY:=nv T bk (fun p i=>-(u p).coeff (d-i.1)) (fun p j=>(v p).coeff j.1) bl;omega
   let s:ℕ:=(m+2*r)/2;have cc:s≤m:=(by omega);have h2s:d<2*s:=by omega
   have bc:∀(i:Fin (m+1-s)) (j:Fin (m+2-s)),ah.coeff (n4 (s+i.1) (s+j.1)) =
    ∑p:Fin (2*r-2),(u p).coeff (s+i.1)*(v p).coeff (s+j.1):=by
    intro i j;rw[an,mv_ca,o,gk (by omega),zero_mul,zero_mul,zero_mul,ev,dc]
    exact gF rfl fun p _ =>n6 (u p) (v p) (s+i.1) (s+j.1)
   have bY:=nv _ (O s cc) (fun p i=>(u p).coeff (s+i.1)) (fun p j=>(v p).coeff (s+j.1)) bc;omega
private def n8 (m : ℕ) : lf :=(∑s∈range (m+1),(nO ℂ s).aeval (fW 0) *(nO ℂ s).aeval (fW 1)) -
 (∑s∈range m,(nO ℂ s).aeval (fW 0) *(nO ℂ (s+2)).aeval (fW 1))
private lemma n9 (P : lg) (g : lf) (pt : lm → ℂ) :
 MvPolynomial.eval pt (P.aeval g)=P.eval (MvPolynomial.eval pt g):=by
 rw[cT,cW];simp[eO,MvPolynomial.algebraMap_eq]
private lemma oa (m a b : ℕ) (h : b < a) (hb : 0 < b) :
 MvPolynomial.eval ![(a:ℂ),(b:ℂ)] (n8 m) =(Nat.card (mE ![a,b] m):ℂ):=by
 have o:=gH (Int.cast (R:=ℂ)) (nj m a b h hb);rw[d5] at o;rw[o,n8]
 simp only[map_sub,map_sum,map_mul,n9,j2,
  cons_val_zero,cons_val_one,nP,Int.cast_sub,bQ,bP,d5]
 exact congr_arg₂ (· - ·) rfl (gF rfl fun s _ =>by rw[Nat.add_assoc])
private def ob (d : ℕ) (F : lf) :
 lf :=
 ∑i∈range (d+1),fT (F.coeff (n4 i (d-i))) *fW 0^i*fW 1^(d-i)
private lemma od (d : ℕ) (F : lf) (x y : ℂ) :
 (fX ![C x*X,C y*X] F).coeff d =MvPolynomial.eval ![x,y] (ob d F):=by
 classical
 induction F using MvPolynomial.induction_on' with
 | monomial a c =>
  have L:a=n4 (a 0) (a 1):=by ext k;fin_cases k<;>simp[n4]
  rw[MvPolynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
   Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ =>pow_zero _),
   Fin.prod_univ_two,Polynomial.smul_eq_C_mul]
  simp only[cons_val_zero,cons_val_one,ob,map_sum,map_mul,map_pow,
   j1,j2,dg]
  have O:(C c*(C x*X)^a 0 *(C y*X)^a 1).coeff d =if a 0+a 1=d then c*x^a 0*y^a 1 else 0:=by
   rw[show C c*(C x*X)^a 0 *(C y*X)^a 1 =C (c*x^a 0*y^a 1)*X^(a 0+a 1) by
    simp only[mul_pow,<-C_pow,C_mul,pow_add];ring,cI,cJ,mul_ite,eo,mul_zero]
   exact if_congr eq_comm rfl rfl
  rw[eo,<-eF,O];by_cases hd:a 0+a 1=d
  · rw[if_pos hd,io (a 0)]
    · have o:d-a 0=a 1:=(by omega);rw[o,<-L,if_pos rfl]
    · intro i _ Z;rw[if_neg (fun h=>Z (n5 (h.symm.trans L)).1),zero_mul,zero_mul]
    · intro h;exact jf (gQ (by omega)) h
  · rw[if_neg hd];symm;refine sum_eq_zero fun i hi=> ?_
    have hi':=je hi
    rw[if_neg (fun h=>by obtain⟨e0,e1⟩:=n5 (h.symm.trans L);omega),zero_mul,zero_mul]
 | add P Q ihP ihQ =>simp only[map_add,cK,ihP,ihQ,ob,mv_ca,add_mul,sum_add_distrib]
private lemma oe (d : ℕ) (F G : lf) :
 ob d (F+G)=ob d F+ob d G:=by
 simp only[ob,mv_ca,map_add,add_mul,sum_add_distrib]
private lemma og (d : ℕ) (f : lg) (α L x y : ℂ) :
 MvPolynomial.eval ![x,y]
  (ob d (f.aeval (fT α*fW 0 +fT L*fW 1))) =f.coeff d*(α*x+L*y)^d:=by
 rw[<-od,cT];simp only[map_sum,eO,map_mul,map_pow,map_add,MvPolynomial.algebraMap_eq,
  MvPolynomial.aeval_C,MvPolynomial.aeval_X,cons_val_zero,cons_val_one,
  Polynomial.algebraMap_eq,Polynomial.finsetSum_coeff]
 have o:∀k:ℕ,(C (f.coeff k) *(C α*(C x*X) +C L*(C y*X))^k).coeff d =
  if k=d then f.coeff k*(α*x+L*y)^k else 0:=fun k=>by
  have O:C α*(C x*X) +C L*(C y*X) =C (α*x+L*y)*X:=by
   simp only[<-eF,<-C_mul,<-add_mul,<-C_add]
  rw[O,mul_pow,<-C_pow,<-eF,<-C_mul,cI,cJ,mul_ite,eo,mul_zero];exact if_congr eq_comm rfl rfl
 simp only[o];by_cases hd:d < f.natDegree+1
 · rw[io d]
   · exact if_pos rfl
   · intro k _ Z;exact if_neg Z
   · intro h;exact jf (gQ hd) h
 · rw[gk (show f.natDegree < d by omega),zero_mul]
   exact sum_eq_zero fun k hk=>if_neg (by have:=je hk;omega)
private lemma oh (d : ℕ) (f g : lg) (o L O h x y : ℂ) :
 MvPolynomial.eval ![x,y]
  (ob d (f.aeval (fT o*fW 0+fT L*fW 1) *g.aeval (fT O*fW 0+fT h*fW 1))) =∑k∈Finset.antidiagonal d,
   (f.coeff k.1*(o*x+L*y)^k.1) *(g.coeff k.2*(O*x+h*y)^k.2):=by
 rw[<-od,eh,Polynomial.coeff_mul];refine gF rfl fun k _ => ?_;rw[od,od,og,og]
private lemma oi (m d : ℕ) (hd : 2 * m < d) : ob d (n8 m)=0:=by
 simp only[ob];refine sum_eq_zero fun i hi=> ?_
 have hc:(n8 m).coeff (n4 i (d-i))=0:=by
  have ms (p q:lf) k:(p-q).coeff k=p.coeff k-q.coeff k:=eq_sub_of_add_eq
   ((mv_ca k _ q).symm.trans (by rw[sub_add_cancel]));simp only[n8,ms,dc]
  have h1:∀s∈range (m+1),(nO ℂ s).coeff i*(nO ℂ s).coeff (d-i)=0:=fun s L=>by
   have h:=je L;by_cases o:s < i
   · rw[gk (by rw[nQ];omega),zero_mul]
   · rw[gk (show (nO ℂ s).natDegree < d-i by rw[nQ];omega),mul_zero]
  have h2:∀s∈range m,(nO ℂ s).coeff i*(nO ℂ (s+2)).coeff (d-i)=0 :=fun s L=>by
    have h:=je L;by_cases o:s < i
    · rw[gk (by rw[nQ];omega),zero_mul]
    · rw[gk (show (nO ℂ (s+2)).natDegree < d-i by rw[nQ];omega),mul_zero]
  simp_rw [n6]
  rw[sum_eq_zero h1,sum_eq_zero h2,cs]
 rw[hc,MvPolynomial.C_0,zero_mul,zero_mul]
private lemma oj (m : ℕ) (hm : 1 ≤ m) (x y : ℂ) :
 MvPolynomial.eval ![x,y] (ob (2*m) (n8 m)) =((m.factorial*(m+1).factorial:ℕ):ℂ)⁻¹ *
   (x^(m-1)*y^m*(((m+1:ℕ):ℂ)*x-(m:ℂ)*y)):=by
 simp only[ob,map_sum,map_mul,map_pow,j1,j2,cons_val_zero,cons_val_one]
 have ms (p q:lf) k:(p-q).coeff k=p.coeff k-q.coeff k:=
  eq_sub_of_add_eq ((mv_ca k _ q).symm.trans (by rw[sub_add_cancel]))
 have a6:∀i∈range (2*m+1),(n8 m).coeff (n4 i (2*m-i)) =
   if i=m then ((m.factorial:ℂ)⁻¹)*((m.factorial:ℂ)⁻¹)
   else if i=m-1 then -(((m-1).factorial:ℂ)⁻¹*((m+1).factorial:ℂ)⁻¹) else 0:=by
  intro i hi;simp only[n8,ms,dc,n6]
  have ai:∀s:ℕ,(nO ℂ s).coeff s=(s.factorial:ℂ)⁻¹ :=fun s=>by
   have:=nR ℂ s;rwa[Polynomial.leadingCoeff,nQ] at this
  have o:∀s k:ℕ,s < k->(nO ℂ s).coeff k=0:=fun s k hsk =>gk (by rwa[nQ]);by_cases ak:i=m
  · rw[ak];have a3:2*m-m=m:=Nat.two_mul m▸Nat.add_sub_cancel m m;rw[if_pos rfl,a3,io m]
    · rw[ai m,sum_eq_zero fun s O=>by
       rw[o s m (je O),zero_mul],cs]
    · intro s O am;rw[o s m (by have:=je O;omega),zero_mul]
    · intro h;exact jf (gQ (hC m)) h
  · rw[if_neg ak];by_cases a7:i=m-1
    · subst a7;have a3:2*m-(m-1)=m+1:=by omega
      rw[if_pos rfl,a3,sum_eq_zero fun s O=>by
       rw[o s (m+1) (je O),mul_zero],zero_sub,io (m-1)]
      · have an:m-1+2=m+1:=(by omega);rw[an,ai (m-1),ai (m+1)]
      · intro s O am;rw[o (s+2) (m+1) (by have:=je O;omega),mul_zero]
      · intro h;exact jf (gQ (by omega)) h
    · rw[if_neg a7,sum_eq_zero fun s O=>by
        have:=je O;by_cases h1:s < i
        · rw[o s i h1,zero_mul]
        · rw[o s (2*m-i) (by omega),mul_zero],
       sum_eq_zero fun s O=>by
        have:=je O;by_cases h1:s < i
        · rw[o s i h1,zero_mul]
        · rw[o (s+2) (2*m-i) (by omega),mul_zero],
       cs]
 rw[gF rfl fun i hi=>by rw[a6 i hi]];have aj:m≠m-1:=by omega
 rw[<-Finset.add_sum_erase _ _ (gQ (show m<2*m+1 by omega)),
  <-Finset.add_sum_erase _ _ (mem_erase.mpr ⟨aj.symm,gQ (by omega)⟩)]
 rw[sum_eq_zero fun i hi=>by
  have h1:i≠m-1:=(mem_erase.mp hi).1;have h2:i≠m:=(mem_erase.mp (mem_erase.mp hi).2).1
  simp[h1,h2],eu]
 simp only[↓reduceIte,aj.symm];have a4:2*m-m=m:=(by omega);have L:2*m-(m-1)=m+1:=by omega
 have a8:((m+1).factorial:ℂ)=((m+1:ℕ):ℂ)*(m.factorial:ℂ):=by exact_mod_cast Nat.factorial_succ m
 have ah:(m.factorial:ℂ)=(m:ℂ)*((m-1).factorial:ℂ):=by
  rcases m with _|m'
  · omega
  · simpa using (show ((m'+1).factorial:ℂ)=((m'+1:ℕ):ℂ)*(m'.factorial:ℂ) by
     exact_mod_cast Nat.factorial_succ m')
 have al:x^m=x^(m-1)*x:=by rw[<-cg,show m-1+1=m by omega]
 have h1:(m.factorial:ℂ)⁻¹*(m.factorial:ℂ)⁻¹=
  (m.factorial:ℂ)⁻¹*(((m+1:ℕ):ℂ)*((m+1).factorial:ℂ)⁻¹):=by
  rw[a8,mul_inv,<-eF ((m+1:ℕ):ℂ),jD (gn (show m+1≠0 by omega)),one_mul]
 have h2:((m-1).factorial:ℂ)⁻¹=(m:ℂ)*(m.factorial:ℂ)⁻¹:=by
  rw[ah,mul_inv,<-eF,jD (gn (show m≠0 by omega)),one_mul]
 rw[a4,L,bS,mul_inv,al,pow_succ y m,h1,h2];ring
private lemma ok {d : ℕ} (hd : 1 ≤ d) {P Q R : lg}
 (hP : P.natDegree = d) (hQ : Q.natDegree = d) (hR : R.natDegree = d)
 (ai : P + Q = R) (al : IsCoprime P Q) (sP sQ sR : Finset ℂ) (aO : ∀ z, P.IsRoot z → z ∈ sP)
 (aN : ∀ z, Q.IsRoot z → z ∈ sQ) (aM : ∀ z, R.IsRoot z → z ∈ sR) :
 d+2≤sP.card+sQ.card+sR.card:=by
 have ar:P≠0:=fun h=>by simp[h] at hP;omega
 have aq:Q≠0:=fun h=>by simp[h] at hQ;omega
 have aI:R≠0:=fun h=>by simp[h] at hR;omega
 let W:lg:=derivative P*Q-P*derivative Q;have aZ:W≠0:=fun hz=>by
  have aU:derivative P*Q=P*derivative Q:=gS hz
  have aA:derivative P≠0:=fun h0=>by have:=Polynomial.derivative_eq_zero.mp h0;omega
  have hlt:=Polynomial.natDegree_derivative_lt (show P.natDegree≠0 by omega)
  have ak:P∣derivative P :=
   al.dvd_of_dvd_mul_left ⟨derivative Q,by rw[mul_comm Q];exact aU⟩
  have aS:=jh ak aA;omega
 have aF:W.natDegree+2≤2*d:=by
  by_cases aX:W.natDegree=0
  · omega
  suffices hle:W.natDegree≤2*d-2 by omega
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk=> ?_
  simp only[W,cL,Polynomial.coeff_mul,Polynomial.coeff_derivative];by_cases aT:k=2*d-1
  · subst aT
    have a8:∀(A B:lg),A.natDegree=d->B.natDegree=d ->(∑x∈Finset.antidiagonal (2*d-1),
      A.coeff (x.1+1)*((x.1+1:ℕ):ℂ)*B.coeff x.2) =
     (d:ℂ)*A.coeff d*B.coeff d:=by
     intro A B hA hB;rw[io (d-1,d)]
     · have aW:d-1+1=d:=(by omega);rw[aW];ring
     · rintro⟨u,v⟩ aL aw;have an:u+v=2*d-1:=iL aL;by_cases hu:d≤u
       · rw[gk (by omega),zero_mul,zero_mul]
       · have hv:d < v:=by
          have aR:u≠d-1:=fun h=>aw (gY h (by omega));omega
         rw[gk (show B.natDegree < v by omega),mul_zero]
     · intro h;exact jf (mem_antidiagonal.mpr (by omega)) h
    have ah:(∑x∈Finset.antidiagonal (2*d-1),P.coeff x.1*(Q.coeff (x.2+1)*((x.2+1:ℕ):ℂ))) =
     ∑x∈Finset.antidiagonal (2*d-1),Q.coeff (x.1+1)*((x.1+1:ℕ):ℂ)*P.coeff x.2:=by
     rw[<-Finset.Nat.sum_antidiagonal_swap];exact gF rfl fun x _ =>mul_comm _ _
    have e1:=a8 P Q hP hQ;have e2:=a8 Q P hQ hP;simp only[bR,dV] at e1 ah e2;rw[e1,ah,e2];ring
  · have hk2:2*d≤k:=by omega
    rw[sum_eq_zero fun x hx=>by
     have:=iL hx;by_cases h1:d≤x.1
     · rw[gk (show P.natDegree < x.1+1 by omega),zero_mul,zero_mul]
     · rw[gk (show Q.natDegree < x.2 by omega),mul_zero],
     sum_eq_zero fun x hx=>by
      have:=iL hx;by_cases h1:d < x.1
      · rw[gk (show P.natDegree < x.1 by omega),zero_mul]
      · rw[gk (show Q.natDegree < x.2+1 by omega),zero_mul,mul_zero],
     cs]
 have aY:W=derivative P*R-P*derivative R:=by
  rw[<-ai,derivative_add];ring
 have Z:∀(A B:lg) (z:ℂ),(X-C z)^(A.rootMultiplicity z-1) ∣
   (derivative A*B-A*derivative B):=by
  intro A B z;rcases hk:A.rootMultiplicity z with _|k'
  · simp
  · have aV:(X-C z)^(k'+1)∣A :=hk▸Polynomial.pow_rootMultiplicity_dvd A z;obtain⟨U,hU⟩:=aV
    have aD:(X-C z)^k'∣derivative A:=by
     rw[hU,aQ,derivative_pow,
      derivative_sub,derivative_X,derivative_C,cs,eo,bm]
     refine dvd_add (iz (dvd_mul_left _ _) U) (iz (kZ _ (Nat.le_succ k')) _)
    have aB:(X-C z)^k'∣A :=dvd_trans (kZ _ (Nat.le_succ k')) ⟨U,hU⟩
    exact dvd_sub (iz aD B) (iz aB _)
 have O:∀(A:lg) (sA:Finset ℂ),A≠0->A.natDegree=d->(∀z,A.IsRoot z->z∈sA) ->
  d≤(∑z∈A.roots.toFinset,(A.rootMultiplicity z-1))+sA.card:=by
  intro A sA aJ hAd aP
  have a4:A.roots.card=A.natDegree :=
   (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits A)).symm
  have av:∀z∈A.roots.toFinset,1≤A.rootMultiplicity z:=fun z hz =>
   Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos aJ).mpr ((jT aJ).mp (iF hz)))
  have ap:(∑z∈A.roots.toFinset,(A.rootMultiplicity z-1)) +A.roots.toFinset.card=A.natDegree:=by
   rw[Finset.card_eq_sum_ones,<-sum_add_distrib,gF rfl (fun z hz=>Nat.sub_add_cancel (av z hz)),
    show (∑z∈A.roots.toFinset,A.rootMultiplicity z) =∑z∈A.roots.toFinset,A.roots.count z from
     gF rfl (fun z _ =>(Polynomial.count_roots A).symm),
    Multiset.toFinset_sum_count_eq A.roots,a4]
  have aj:A.roots.toFinset.card≤sA.card :=jX fun z hz=>aP z ((jT aJ).mp (iF hz));omega
 have o:Disjoint P.roots.toFinset Q.roots.toFinset :=disjoint_left.mpr fun z hp hq=>by
   have d1:=Polynomial.dvd_iff_isRoot.mpr ((jT ar).mp (iF hp))
   have d2:=Polynomial.dvd_iff_isRoot.mpr ((jT aq).mp (iF hq))
   exact Polynomial.not_isUnit_X_sub_C z (al.isUnit_of_dvd' d1 d2)
 have a3:Disjoint P.roots.toFinset R.roots.toFinset :=disjoint_left.mpr fun z hp hr=>by
   have ep:P.eval z=0:=(jT ar).mp (iF hp);have er:R.eval z=0:=(jT aI).mp (iF hr)
   have aK:Q.eval z=0:=by have:=gH (Polynomial.eval z) ai;rw[cy,ep,er,ev] at this;exact this
   exact disjoint_left.mp o hp (Multiset.mem_toFinset.mpr ((jT aq).mpr aK))
 have a0:Disjoint Q.roots.toFinset R.roots.toFinset :=disjoint_left.mpr fun z hq hr=>by
   have aK:Q.eval z=0:=(jT aq).mp (iF hq);have er:R.eval z=0:=(jT aI).mp (iF hr)
   have ep:P.eval z=0:=by have:=gH (Polynomial.eval z) ai;rw[cy,aK,er,eu] at this;exact this
   exact disjoint_left.mp o (Multiset.mem_toFinset.mpr ((jT ar).mpr ep)) hq
 let S:Finset ℂ:=P.roots.toFinset∪Q.roots.toFinset∪R.roots.toFinset
 let L (z:ℂ):ℕ :=if z∈P.roots.toFinset then P.rootMultiplicity z-1
  else if z∈Q.roots.toFinset then Q.rootMultiplicity z-1
  else R.rootMultiplicity z-1
 have a5:(∏z∈S,(X-C z)^L z)∣W:=by
  refine Finset.prod_dvd_of_coprime (fun z _ w _ aw =>
   (Polynomial.pairwise_coprime_X_sub_C Function.injective_id aw).pow) fun z hz=> ?_
  by_cases hp:z∈P.roots.toFinset
  · simp only[L,hp,↓reduceIte];exact Z P Q z
  · by_cases hq:z∈Q.roots.toFinset
    · simp only[L,hp,hq,↓reduceIte]
      have:W= -(derivative Q*P-Q*derivative P):=by dsimp[W];ring
      rw[this];exact(Z Q P z).neg_right
    · simp only[L,hp,hq,↓reduceIte];rw[aY]
      have:derivative P*R-P*derivative R =
       -(derivative R*P-R*derivative P):=by ring
      rw[this];exact(Z R P z).neg_right
 have a6:(∏z∈S,(X-C z)^L z).natDegree =∑z∈S,L z:=by
  rw[Polynomial.natDegree_prod _ _ fun z _ =>gr _ (Polynomial.X_sub_C_ne_zero z)]
  exact gF rfl fun z _ =>by rw[c6,Polynomial.natDegree_X_sub_C,eo]
 have ao:(∑z∈S,L z)≤W.natDegree :=a6▸jh a5 aZ
 have am:(∑z∈S,L z) =(∑z∈P.roots.toFinset,(P.rootMultiplicity z-1)) +
  (∑z∈Q.roots.toFinset,(Q.rootMultiplicity z-1)) +(∑z∈R.roots.toFinset,(R.rootMultiplicity z-1)):=by
  have a7:Disjoint (P.roots.toFinset∪Q.roots.toFinset) R.roots.toFinset :=
   disjoint_union_left.mpr ⟨a3,a0⟩
  rw[sum_union a7,sum_union o]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (gF rfl fun z hz=>if_pos hz) (gF rfl fun z hz=>by
    dsimp only[L];rw[if_neg (disjoint_left.mp o.symm hz),if_pos hz]))
   (gF rfl fun z hz=>by
    dsimp only[L];rw[if_neg (disjoint_left.mp a3.symm hz),if_neg (disjoint_left.mp a0.symm hz)])
 have h1:=O P sP ar hP aO;have h2:=O Q sQ aq hQ aN;have h3:=O R sR aI hR aM;omega
private def ol (v w : lj) : Prop:=v.1*w.2=v.2*w.1
private instance : DecidableRel ol:=fun _ _ =>Classical.propDecidable _
private lemma om {v w : lj} (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0)) :
 ol v w↔∃c:ℂ,c≠0/\w=(c*v.1,c*v.2):=by
 constructor
 · intro h;change v.1*w.2=v.2*w.1 at h;by_cases o:v.1≠0
   · refine⟨w.1/v.1,jB (fun O=> ?_) o,gY (jC _ o).symm ?_⟩
     · rw[O,mul_zero] at h;exact hw (gY O (ae (gR h) o))
     · apply gv o
       exact h.trans (by rw[<-eF,j0 _ o,mul_comm])
   · have Z:v.1=0:=not_not.mp o;have L:v.2≠0:=fun L=>hv (gY Z L);rw[Z,zero_mul] at h
     have O:w.1=0:=ae (gR h.symm) L;have a0:w.2≠0:=fun a0=>hw (gY O a0)
     exact⟨w.2/v.2,jB a0 L,gY (by simp[O,Z]) (jC _ L).symm⟩
 · rintro⟨c,_,rfl⟩;unfold ol;ring
private abbrev ms1_z0:=@eq_neg_of_add_eq_zero_right
private abbrev ms1_z1:=@eq_neg_of_add_eq_zero_left
private abbrev ms1_z2:=@Nat.le_of_add_le_add_left
private lemma ms1_z6 (a b : ℂ) : fT (a+b)=fT a+fT b:=MvPolynomial.C_add
private abbrev ms1_k5:=@Nat.one_le_of_lt
private abbrev ms1_r:=@two_ne_zero
private abbrev ms1_U:=@mul_right_comm
private abbrev ms1_k:=@mul_left_comm
private abbrev ms1_k0:=@Nat.add_le_add_left
private abbrev ms1_3:=@Nat.le_add_left
private abbrev ms1_x:=@Nat.add_le_add_right
private abbrev ms1_lr:=@Nat.le_of_add_le_add_right
private abbrev ms1_t:=@add_le_add
private abbrev ms1_u:=@Nat.sub_add_cancel
private abbrev ms1_l:=@sub_eq_add_neg
private abbrev ms1_f {σ R} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R := p.coeff m
private abbrev ms1_4:=@lt_of_le_of_ne
private abbrev ms1_h:=@Nat.sub_ne_zero_of_lt
private abbrev ms1_j:=@Nat.eq_zero_of_not_pos
private abbrev ms1_e:=@MvPolynomial.eval
private lemma ms1_5 (a b : ℂ) : fT (a*b)=fT a*fT b:=MvPolynomial.C_mul
private abbrev ms1_T:=@zero_mul
private abbrev ms1_V:=@mul_zero
private abbrev ms1_W:=@Nat.min_le_right
private abbrev ms1_2:=@one_ne_zero
private abbrev ms1_0:=@cons_val_zero
private abbrev ms1_1:=@cons_val_one
private abbrev ms1_A:=@MvPolynomial.aeval_C
private abbrev ms1_q {F : Type} [AddMonoidWithOne F] [CharZero F] (n : ℕ) [n.AtLeastTwo] :
 (OfNat.ofNat n : F)≠0:=OfNat.ofNat_ne_zero n
private lemma ms1_N (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℂ)≠0:=ms1_q n
private abbrev ms1_v (u : lj) : lf:=fT u.1*fW 0+fT u.2*fW 1
private abbrev ms1_Z:=@Classical.byContradiction
private lemma ms1_s {P : lm -> Prop} (a : P 0) (b : P 1) : ∀ i, P i
 | ⟨0,_⟩=>a | ⟨1,_⟩=>b | ⟨_+2,h⟩=>gZ (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
private lemma ms1_nw {a b : ℕ} (h : a ≤ b) : ¬b+1≤a:=not_le_of_gt (jN h)
private def ms1_m (w x y z : ℂ) (i j : lm) : ℂ:=
 match i.1,j.1 with | 0,0=>w | 0,_+1=>x | _+1,0=>y | _+1,_+1=>z
private lemma ms1_H (p) (x y : lf) : ms1_e p (x+y)=ms1_e p x+ms1_e p y:=ef _ _ _
private lemma ms1_9 (p) (x y : lf) : ms1_e p (x-y)=ms1_e p x-ms1_e p y:=map_sub _ _ _
private lemma ms1_o (p) (x y : lf) : ms1_e p (x*y)=ms1_e p x*ms1_e p y:=eh _ _ _
private lemma ms1_Y (u : lf) (x y : lg) : (x*y).aeval u=x.aeval u*y.aeval u:=eh _ _ _
private lemma ms1_7 (u : lf) (c : ℂ) : (C c:lg).aeval u=fT c:=cZ u c
private lemma ms1_I (u : lf) : (1 : lg).aeval u=1:=map_one _
private lemma ms1_X (u : lf) : (0 : lg).aeval u=0:=map_zero _
private lemma ms1_C (g : lm -> lf) (x y : lf) : fX g (x+y)=fX g x+fX g y:=ef _ _ _
private lemma ms1_B (g : lm -> lf) (x y : lf) : fX g (x*y)=fX g x*fX g y:=eh _ _ _
private def ms1_z (m : ℕ) : lj:=(((m+1:ℕ):ℂ),-(m:ℂ))
private def ms1_w (O L : lj) (p q : ℕ) (w : lj) : ℕ:=
 (if ol w O then p else 0)+(if ol w L then q else 0)
private def ms1_n (m : ℕ) (O L : lj) (x y z a b c p q : ℕ) : ℕ:=
 let f e u:=if 0 < e/\¬ol (1,0) u/\¬ol (0,1) u/\¬ol (ms1_z m) u then 1 else 0
 (if x < a then 1 else 0)+(if y < b then 1 else 0)+(if z < c then 1 else 0)+f p O+f q L
private lemma ms1_E {u w : lj} (h : ol u w) : ol w u:=(eG w.1 u.2).trans (h.symm.trans (eG u.1 w.2))
private lemma ms1_F {u v w : lj} : v≠(0,0)->ol u v->ol v w->ol u w:=fun hv h1 h2=>
 if h:v.1=0 then gv (fun k=>hv (gY h k))
  (by rw[<-eF,<-eF,eG v.2 u.1,h1,ms1_U v.2,<-h2,h,ms1_V,ms1_T,ms1_T])
 else gv h (by rw[ms1_k v.1 u.1,h2,<-eF u.1,h1,eF,ms1_k u.2])
private lemma ms1_J {u v w A B : lj} : A≠(0,0)->B≠(0,0)->¬ol u v->¬ol u w->¬ol v w->
 ol u A\/ol u B->ol v A\/ol v B->ol w A\/ol w B->False:=
 fun hA hB h1 h2 h3 r1 r2 r3=>r1.elim (fun a=>r2.elim (fun b=>h1 (ms1_F hA a (ms1_E b))) fun b=>
   r3.elim (fun c=>h2 (ms1_F hA a (ms1_E c))) fun c=>h3 (ms1_F hB b (ms1_E c)))
  fun a=>r2.elim (fun b=>r3.elim (fun c=>h3 (ms1_F hA b (ms1_E c)))
   fun c=>h2 (ms1_F hB a (ms1_E c))) fun b=>h1 (ms1_F hB a (ms1_E b))
private lemma ms1_K (m : ℕ) (hm : 1 ≤ m) :
 ((1:ℂ),(0:ℂ))≠(0,0)/\((0:ℂ),(1:ℂ))≠(0,0)/\ms1_z m≠(0,0)/\
 ¬ol (1,0) (0,1)/\¬ol (1,0) (ms1_z m)/\¬ol (0,1) (ms1_z m):=
 ⟨fun h=>ms1_2 (gH Prod.fst h),fun h=>ms1_2 (gH Prod.snd h),
  fun h=>gn (Nat.succ_ne_zero m) (gH Prod.fst h),
  fun h=>ms1_2 ((en _).symm.trans (h.trans (ms1_T _))),
  fun h=>gn (iG hm) (neg_eq_zero.mp ((en _).symm.trans (h.trans (ms1_T _)))),
  fun h=>gn (Nat.succ_ne_zero m) ((en _).symm.trans (h.symm.trans (ms1_T _)))⟩
private lemma ms1_L {w : lj} : ol (1,0) w ↔ w.2=0:=
 ⟨fun h=>by rw[ol,en,ms1_T] at h;exact h,fun h=>by rw[ol,h,ms1_V,ms1_T]⟩
private lemma ms1_O {w : lj} : ol (0,1) w ↔ w.1=0:=
 ⟨fun h=>by rw[ol,ms1_T,en,eq_comm] at h;exact h,fun h=>by rw[ol,h,ms1_T,ms1_V]⟩
private lemma ms1_g {x y : ℂ} {U : lj} (h : U.1 * x + U.2 * y = 0) : ol (y,-x) U:=
 by rw[ol,eG y,ms1_z0 h,neg_mul,eG U.1]
private lemma ms1_a {m p q : ℕ} {c r : ℂ} {U V : lj} : 2≤m->c≠0->U≠(0,0)->V≠(0,0)->
 (∀x y:ℂ,c*(U.1*x+U.2*y)^p*(V.1*x+V.2*y)^q=r*(x^(m-1)*y^m*(((m + 1 : ℕ) : ℂ)*x-(m:ℂ)*y)))->False:=
 fun hm hc hU hV H=>
 have f (x y:ℂ) (z:x^(m-1)*y^m*(↑(m+1)*x-(m:ℂ)*y)=0):ol (y,-x) U\/ol (y,-x) V:=
  (gR ((H x y).trans (by rw[z,ms1_V]))).imp (fun h=>ms1_g (gs (ae (gR h) hc))) fun h=>ms1_g (gs h)
 let⟨_,_,_,j1,j2,j3⟩:=ms1_K m (ms1_k5 hm);have a {w:lj} (h:ol (0,-1) w):ol (0,1) w:=ms1_O.mpr (by
  rw[ol,ms1_T,cm,eq_comm,neg_eq_zero] at h;exact h)
 ms1_J hU hV j1 j2 j3 ((@neg_zero ℂ _).symm▸f 0 1 (by rw[zero_pow (ms1_h hm),ms1_T,ms1_T]))
  ((f 1 0 (by rw[zero_pow (iG (gB Nat.zero_lt_two hm)),ms1_V,ms1_T])).imp a a)
  (f (m:ℂ) ↑(m+1) (by rw[eG _ (m:ℂ),sub_self,ms1_V]))
private def ms1_b (m x y z : ℕ) (t c : ℂ) (a b e p q : ℕ) (O L : lj) : lg :=
 let U (w:lj):lg:=X+C (w.2/(w.1+w.2*t))
 let q0 (k:ℕ) (w:lj):=if ¬ol (1,0) w/\¬ol (0,1) w/\¬ol (ms1_z m) w then k else 0
 C c*(U (1,0)^(a-x)*U (0,1)^(b-y)*U (ms1_z m)^(e-z)*(U O^q0 p O*U L^q0 q L))
private lemma ms1_o0 {m x y z d E H K F J M aD aB R aw : ℕ} {t c1 c2 l : ℂ} {Z A a7 G : lj} :
 1≤m->1≤d->x=min E F->y=min H J->z=min K M->(0:ℂ)+1*t≠0->(ms1_z m).1+(ms1_z m).2*t≠0->
 Z.1+Z.2*t≠0->A.1+A.2*t≠0->a7.1+a7.2*t≠0->G.1+G.2*t≠0->
 (∀{p q:lj},p.1+p.2*t≠0->q.1+q.2*t≠0->¬ol p q->-(p.2/(p.1+p.2*t))≠-(q.2/(q.1+q.2*t)))->
 c1≠0->c2≠0->l≠0->(ms1_b m x y z t c1 E H K aD aB Z A).natDegree=d->
 (ms1_b m x y z t c2 F J M R aw a7 G).natDegree=d->
 (ms1_b m x y z t l (m-1) m 1 0 0 (1,0) (1,0)).natDegree=d->
 ms1_b m x y z t c1 E H K aD aB Z A+ms1_b m x y z t c2 F J M R aw a7 G=
  ms1_b m x y z t l (m-1) m 1 0 0 (1,0) (1,0)->
 d+2≤ms1_n m Z A x y z E H K aD aB+ms1_n m a7 G x y z F J M R aw+
  ((if x < m-1 then 1 else 0)+(if y < m then 1 else 0)+(if z < 1 then 1 else 0)):=by
 intro B hd ex ey ez r u n3 n4 n5 n6 nt h1 h2 bl dA dB dH bh
 let⟨_,_,_,V,W,Y⟩:=ms1_K m B;have o:(1:ℂ)+0*t≠0:=by rw[ms1_T,eu];exact ms1_2
 let T:=ms1_z m;let g (w:lj):ℂ:=-(w.2/(w.1+w.2*t))
 let f (k:ℕ) (w:lj):=if ¬ol (1,0) w/\¬ol (0,1) w/\¬ol T w then k else 0
 let s (k:ℕ) (w:lj):Finset ℂ:=if 0 < k then {g w} else ∅
 let i (a b e p q:ℕ) (O L:lj):=s (a-x) (1,0)∪(s (b-y) (0,1)∪(s (e-z) T∪(s (f p O) O∪s (f q L) L)))
 have sr {k:ℕ} {v:lj} {w:ℂ} (h:((X+C (v.2/(v.1+v.2*t)))^k).eval w=0):0 < k/\w=g v:=
  match k,h with
  | 0,h=>gZ (ms1_2 (by rwa[pow_zero,cG] at h))
  | k+1,h=>⟨Nat.succ_pos k,ms1_z1 (by rw[cC] at h;have e:=gs h;rwa[cy,eval_X,eval_C] at e)⟩
 have j {c a b e p q O L w} (hc:c≠0) (hw:(ms1_b m x y z t c a b e p q O L).IsRoot w):
  (x < a/\w=g (1,0))\/(y < b/\w=g (0,1))\/(z < e/\w=g T)\/
   (0 < f p O/\w=g O)\/(0 < f q L/\w=g L):=by
  have h:=ae (gR (by rwa[IsRoot,ms1_b,cx,eval_C] at hw)) hc;rw[cx,cx,cx] at h
  rcases gR h with h|h
  · rcases gR h with h|h
    · rcases gR h with h|h
      · exact let⟨k,e⟩:=sr h;gh ⟨tsub_pos_iff_lt.mp k,e⟩
      · exact let⟨k,e⟩:=sr h;gi (gh ⟨tsub_pos_iff_lt.mp k,e⟩)
    · exact let⟨k,e⟩:=sr h;gi (gi (gh ⟨tsub_pos_iff_lt.mp k,e⟩))
  · rw[cx] at h;exact gi (gi (gi ((gR h).imp sr sr)))
 have m0 {k v w} (h:0 < k/\w=g v):w∈s k v:=by dsimp only[s];rw[if_pos h.1];exact fh.mpr h.2
 have S {c a b e p q O L w} (hc:c≠0) (hw:(ms1_b m x y z t c a b e p q O L).IsRoot w):
  w∈i a b e p q O L:=by
  have l1 {w} {u v:Finset ℂ} (h:w∈u):w∈u∪v:=mem_union_left v h
  have l2 {w} {u v:Finset ℂ} (h:w∈v):w∈u∪v:=mem_union_right u h
  rcases j hc hw with ⟨k,e⟩|⟨k,e⟩|⟨k,e⟩|h|h
  exacts[l1 (m0 ⟨tsub_pos_iff_lt.mpr k,e⟩),l2 (l1 (m0 ⟨tsub_pos_iff_lt.mpr k,e⟩)),
   l2 (l2 (l1 (m0 ⟨tsub_pos_iff_lt.mpr k,e⟩))),l2 (l2 (l2 (l1 (m0 h)))),l2 (l2 (l2 (l2 (m0 h))))]
 have sc (k v):(s k v).card≤(if 0 < k then 1 else 0):=by
  dsimp only[s];split_ifs;exacts[(card_singleton _).le,iw 0]
 have cu {u v:Finset ℂ} {a b} (p:u.card≤a) (q:v.card≤b):(u∪v).card≤a+b:=
  gA (card_union_le u v) (ms1_t p q)
 have D (a b e p q O L):(i a b e p q O L).card≤ms1_n m O L x y z a b e p q:=by
  have fe (k v):(if 0 < f k v then 1 else 0)=
   if 0 < k/\¬ol (1,0) v/\¬ol (0,1) v/\¬ol T v then 1 else 0:=by
   by_cases c:¬ol (1,0) v/\¬ol (0,1) v/\¬ol T v
   · rw[show f k v=k from if_pos c];exact if_congr ⟨fun h=>⟨h,c⟩,And.left⟩ rfl rfl
   · rw[show f k v=0 from if_neg c];exact(if_neg fun h=>c h.2).symm
  have ts (u v):(if u < v then 1 else 0)=if 0 < v-u then 1 else 0:=
   if_congr tsub_pos_iff_lt.symm rfl rfl
  dsimp only[ms1_n,T] at fe ⊢;rw[<-fe p O,<-fe q L,ts x,ts y,ts z,add_assoc,add_assoc,add_assoc]
  exact cu (sc _ _) (cu (sc _ _) (cu (sc _ _) (cu (sc _ _) (sc _ _))))
 have n {c a b e p q O L w} (hc:c≠0) (k1:O.1+O.2*t≠0) (k2:L.1+L.2*t≠0)
  (hw:(ms1_b m x y z t c a b e p q O L).IsRoot w):
  (w=g (1,0)->x < a)/\(w=g (0,1)->y < b)/\(w=g T->z < e):=by
  have U {k v} (h:0 < f k v):¬ol (1,0) v/\¬ol (0,1) v/\¬ol T v:=by
   dsimp only[f] at h;split_ifs at h with c;exacts[c,by cases h]
  rcases j hc hw with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact⟨fun _=>k,fun e=>gZ (nt o r V e),fun e=>gZ (nt o u W e)⟩
  · exact⟨fun e=>gZ (nt o r V e.symm),fun _=>k,fun e=>gZ (nt r u Y e)⟩
  · exact⟨fun e=>gZ (nt o u W e.symm),fun e=>gZ (nt r u Y e.symm),fun _=>k⟩
  · let⟨a1,a2,a3⟩:=U k
    exact⟨fun e=>gZ (nt o k1 a1 e.symm),fun e=>gZ (nt r k1 a2 e.symm),fun e=>gZ (nt u k1 a3 e.symm)⟩
  · let⟨a1,a2,a3⟩:=U k
    exact⟨fun e=>gZ (nt o k2 a1 e.symm),fun e=>gZ (nt r k2 a2 e.symm),fun e=>gZ (nt u k2 a3 e.symm)⟩
 have nz {P:lg} (h:P.natDegree=d):P≠0:=fun e=>iG hd (by rwa[e,aC,eq_comm] at h)
 refine gA (ok hd dA dB dH bh (EuclideanDomain.isCoprime_of_dvd (fun⟨h,_⟩=>nz dA h)
  fun q hq _ ⟨q1,e1⟩ ⟨q2,e2⟩=>?_) _ _ _ (fun _=>S h1) (fun _=>S h2) (fun _=>S bl))
  (ms1_t (ms1_t (D _ _ _ _ _ _ _) (D _ _ _ _ _ _ _)) ?_)
 · let⟨w,hw⟩:=IsAlgClosed.exists_root q (lt_of_le_of_ne (zero_le_degree_iff.mpr
    fun h=>nz dA (e1.trans (h▸ms1_T q1))) (Ne.symm fun h=>hq (isUnit_iff_degree_eq_zero.mpr h))).ne'
   have mr {P q1} (e:P=q*q1):IsRoot P w:=by rw[IsRoot,e,cx,hw.eq_zero,ms1_T]
   have N:=n h1 n3 n4 (mr e1);have Q:=n h2 n5 n6 (mr e2)
   rcases j bl (by rw[IsRoot,<-bh,cy,e1,e2,cx,cx,hw.eq_zero,ms1_T,ev,ms1_T]) with
    ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨k,_⟩|⟨k,_⟩
   · exact(lt_min (N.1 e) (Q.1 e)).ne ex
   · exact(lt_min (N.2.1 e) (Q.2.1 e)).ne ey
   · exact(lt_min (N.2.2 e) (Q.2.2 e)).ne ez
   all_goals dsimp only[f] at k;rw[ite_self] at k;cases k
 · have h:=D (m-1) m 1 0 0 (1,0) (1,0)
   dsimp only[ms1_n] at h;rwa[if_neg (fun w:0 < 0/\_=>nomatch w.1),eu,eu] at h
private lemma oo (m : ℕ) (hm : 2 ≤ m) (cA cB : ℂ) (cj : cA ≠ 0) (ci : cB ≠ 0) (Z a4 a7 a6 : lj)
 (b5 : Z ≠ (0, 0)) (b4 : a4 ≠ (0, 0)) (cl : a7 ≠ (0, 0)) (ck : a6 ≠ (0, 0))
 (aD aB aA aw : ℕ) (ha : aD + aB = 2 * m) (hb : aA + aw = 2 * m) (d4 : ¬ ol Z a4) (d3 : ¬ ol a7 a6)
 (cR : ∀ x y : ℂ, cA * (Z.1 * x + Z.2 * y) ^ aD * (a4.1 * x + a4.2 * y) ^ aB +
  cB * (a7.1 * x + a7.2 * y) ^ aA * (a6.1 * x + a6.2 * y) ^ aw =
  x ^ (m - 1) * y ^ m * (((m + 1 : ℕ) : ℂ) * x - (m : ℂ) * y)) :
 let vx:lj:=(1,0);let vy:lj:=(0,1);let vz:lj:=(((m+1:ℕ):ℂ),-(m:ℂ))
 let am (O L:lj) (ah a8:ℕ) (w:lj):ℕ :=(if ol w O then ah else 0)+(if ol w L then a8 else 0)
 let aU:=am Z a4 aD aB vx;let b9:=am a7 a6 aA aw vx;let vAy:=am Z a4 aD aB vy
 let vBy:=am a7 a6 aA aw vy;let aT:=am Z a4 aD aB vz;let b8:=am a7 a6 aA aw vz
 let gx:=min (m-1) (min aU b9);let gy:=min m (min vAy vBy);let gz:=min 1 (min aT b8)
 let d:=2*m-(gx+gy+gz)
 let nA:=(if gx < aU then 1 else 0)+(if gy < vAy then 1 else 0) +(if gz < aT then 1 else 0) +
  (if 0 < aD /\ ¬ol vx Z /\ ¬ol vy Z /\ ¬ol vz Z then 1 else 0) +
  (if 0 < aB /\ ¬ol vx a4 /\ ¬ol vy a4 /\ ¬ol vz a4 then 1 else 0)
 let nB:=(if gx < b9 then 1 else 0)+(if gy < vBy then 1 else 0) +(if gz < b8 then 1 else 0) +
  (if 0 < aA /\ ¬ol vx a7 /\ ¬ol vy a7 /\ ¬ol vz a7 then 1 else 0) +
  (if 0 < aw /\ ¬ol vx a6 /\ ¬ol vy a6 /\ ¬ol vz a6 then 1 else 0)
 let nH:=(if gx < m-1 then 1 else 0)+(if gy < m then 1 else 0)+(if gz<1 then 1 else 0)
 gx=min aU b9/\gy=min vAy vBy/\gz=min aT b8 /\1≤d/\d+2≤nA+nB+nH:=by
 intro _ _ _ _ E F H J K M x y z d _ _ _;let _:=d4;let _:=d3;let T:=ms1_z m
 have u1:E=ms1_w Z a4 aD aB (1,0):=rfl;have u2:F=ms1_w a7 a6 aA aw (1,0):=rfl
 have y1:H=ms1_w Z a4 aD aB (0,1):=rfl;have y2:J=ms1_w a7 a6 aA aw (0,1):=rfl
 have z1:K=ms1_w Z a4 aD aB T:=rfl;have z2:M=ms1_w a7 a6 aA aw T:=rfl;clear_value E F H J K M
 have B:1≤m:=ms1_k5 hm;let⟨K1,K2,K3,V,W,Y⟩:=ms1_K m B
 let i (e:ℕ) (w:lj):=if ¬ol (1,0) w/\¬ol (0,1) w/\¬ol T w then e else 0
 have o:∀{t:ℂ},(1:ℂ)+0*t≠0:=by intro t;rw[ms1_T,eu];exact ms1_2
 let⟨t,r,u,f,n4',n5',n6'⟩:∃t:ℂ,(0:ℂ)+1*t≠0/\(T.1+T.2*t≠0)/\(Z.1+Z.2*t≠0)/\
  (a4.1+a4.2*t≠0)/\(a7.1+a7.2*t≠0)/\(a6.1+a6.2*t≠0):=by
  let g (w:lj):lg:=C w.1+C w.2*X;have nz {w:lj} (h:w≠(0,0)):g w≠0:=fun e=>h (gY
   (by have z:=gH (eval 0) e;rwa[cy,cx,eval_C,eval_C,eval_X,ms1_V,eu,cH] at z)
   (by have z:=gH (fun P=>P.coeff 1) e
       rwa[cK,coeff_C_of_ne_zero ms1_2,ev,cI,coeff_X_one,eo,aG] at z))
  by_contra h;refine gq (gq (gq (gq (gq (nz K2) (nz K3)) (nz b5)) (nz b4)) (nz cl)) (nz ck)
   (nM _ 0 fun n _=>by
    have p (w:lj):(g w).eval (n:ℂ)=w.1+w.2*n:=by rw[cy,cx,eval_C,eval_C,eval_X]
    rw[cx,cx,cx,cx,cx,p,p,p,p,p,p];by_contra z
    have l:=@left_ne_zero_of_mul ℂ _;have k:=@right_ne_zero_of_mul ℂ _
    exact h ⟨n,l (l (l (l (l z)))),k (l (l (l (l z)))),k (l (l (l z))),k (l (l z)),k (l z),k z⟩)
 let I (w:lj):lg:=C (w.1+w.2*t)*X+C w.2;let U (w:lj):lg:=X+C (w.2/(w.1+w.2*t))
 let S (w:lj):ℂ:=-(w.2/(w.1+w.2*t))
 have s (w:lj) (h:w.1+w.2*t≠0):I w=C (w.1+w.2*t)*U w/\(I w).natDegree=1:=
  ⟨by ext;rw[eI,<-C_mul,j0 _ h],by rw[natDegree_add_C,gl h,aE]⟩
 have fo {p q} (a:p.1+p.2*t≠0) (b:q.1+q.2*t≠0):ol p q↔U p=U q:=
  ⟨fun h=>gH (X+C ·) ((div_eq_div_iff a b).mpr (by rw[eI,eI,<-h,eG p.1,<-eF,<-eF,eG p.2 q.2])),
   fun e=>by
    have h:=gH (fun P=>P.coeff 0) e
    simp only[U,cK,coeff_X_zero,coeff_C_zero,ev,div_eq_div_iff a b] at h
    rw[eI,eI,<-eF,<-eF,eG p.2 q.2] at h;rw[ol,eG,add_right_cancel h,eG]⟩
 have nt {p q} (a:p.1+p.2*t≠0) (b:q.1+q.2*t≠0) (h:¬ol p q):S p≠S q:=
  fun e=>h ((fo a b).mpr (gH (X+C ·) (neg_injective e)))
 have ak {p q} (a:p.1+p.2*t≠0) (b:q.1+q.2*t≠0) (h:¬ol p q):IsCoprime (U p) (U q):=by
   have e:∀q,U q=X-C (S q):=fun _=>by rw[C_neg,sub_neg_eq_add]
   rw[e,e];exact pairwise_coprime_X_sub_C (fun _ _=>id) (nt a b h)
 have aX {c O L p q} (hc:c≠0) (a:O.1+O.2*t≠0) (b:L.1+L.2*t≠0):∃c':ℂ,c'≠0/\
  C c*I O^p*I L^q=C c'*(U (1,0)^ms1_w O L p q (1,0)*U (0,1)^ms1_w O L p q (0,1)*U T^ms1_w O L p q T*
   (U O^i p O*U L^i q L)):=
  ⟨c*(O.1+O.2*t)^p*(L.1+L.2*t)^q,gq (gq hc (gr _ a)) (gr _ b),by
   have D (w:lj) (k:w.1+w.2*t≠0) (e:ℕ):U w^e=U (1,0)^(if ol (1,0) w then e else 0)*
    U (0,1)^(if ol (0,1) w then e else 0)*U T^(if ol T w then e else 0)*U w^i e w:=by
    have z0:∀{a b},¬ol a b->ol a w->¬ol b w:=
     fun h x y=>h (ms1_F (fun z=>k (by rw[z,ms1_T,eu])) x (ms1_E y))
    dsimp only[i];by_cases x:ol (1,0) w
    · rw[if_pos x,if_neg (z0 V x),if_neg (z0 W x),if_neg fun h=>h.1 x,pow_zero,pow_zero,
       pow_zero,eo,eo,eo,(fo o k).mp x]
    · rw[if_neg x,pow_zero,en];by_cases y:ol (0,1) w
      · rw[if_pos y,if_neg (z0 Y y),if_neg fun h=>h.2.1 y,pow_zero,pow_zero,eo,eo,(fo r k).mp y]
      · rw[if_neg y,pow_zero,en];by_cases z:ol T w
        · rw[if_pos z,if_neg fun h=>h.2.2 z,pow_zero,eo,(fo u k).mp z]
        · rw[if_neg z,if_pos ⟨x,y,z⟩,pow_zero,en]
   rw[(s O a).1,(s L b).1,mul_pow,mul_pow,<-C_pow,<-C_pow];simp only[C_mul,ms1_w,pow_add]
   conv_lhs=>rw[D O a p,D L b q]
   ring⟩
 let N:=C cA*I Z^aD*I a4^aB;let Q:=C cB*I a7^aA*I a6^aw;let A:=I (1,0)^(m-1)*I (0,1)^m*I T^1
 have aO:N+Q=A:=gu (nM _ 0 fun n _=>by
  have hL (w:lj):(w.1+w.2*t)*(n:ℂ)+w.2=w.1*(n:ℂ)+w.2*(t*(n:ℂ)+1):=by
   rw[add_mul,eF,add_assoc,<-mul_add_one]
  simp only[N,Q,A,I,cz,cy,cx,cC,eval_C,eval_X,hL]
  simp only[T,ms1_z,pow_one,en,ms1_T,eu,ev,neg_mul,<-ms1_l];exact sub_eq_zero.mpr (cR n (t*n+1)))
 let⟨c1,h1,aZ⟩:=aX (p:=aD) (q:=aB) cj f n4';let⟨c2,h2,aY⟩:=aX (p:=aA) (q:=aw) ci n5' n6'
 rw[<-u1,<-y1,<-z1] at aZ;rw[<-u2,<-y2,<-z2] at aY
 let l:=((1:ℂ)+0*t)^(m-1)*((0:ℂ)+1*t)^m*(T.1+T.2*t)^1
 have bl:l≠0:=gq (gq (gr _ o) (gr _ r)) (gr _ u);have R:A=C l*(U (1,0)^(m-1)*U (0,1)^m*U T^1):=by
  dsimp only[A,l];rw[(s (1,0) o).1,(s (0,1) r).1,(s T u).1];simp only[mul_pow,<-C_pow,C_mul];ring
 clear_value l
 have aL (w O L:lj) (k e p q:ℕ) (hw:w.1+w.2*t≠0) (cw:O.1+O.2*t≠0) (cv:L.1+L.2*t≠0) (h1:¬ol w O)
  (h2:¬ol w L) (hA:U w^k∣U (1,0)^E*U (0,1)^H*U T^K) (hB:U w^k∣U (1,0)^F*U (0,1)^J*U T^M)
  (hH:A=C l*(U w^e*(U O^p*U L^q))):k≤e:=by
   have d1:U w^k∣N:=by dsimp only[N];rw[aZ];exact iA (iz hA _) _
   have d2:U w^k∣Q:=by dsimp only[Q];rw[aY];exact iA (iz hB _) _
   have cf:U w^k∣A:=aO▸dvd_add d1 d2;rw[hH,<-eF,eG (C l),eF] at cf
   have bY:IsCoprime (U w^k) (C l*(U O^p*U L^q)):=
    IsCoprime.mul_right ⟨0,C l⁻¹,by rw[ms1_T,ev,<-C_mul,kW bl,map_one]⟩
     (IsCoprime.mul_right (ak hw cw h1).pow (ak hw cv h2).pow)
   simpa only[c6,U,jU,eo] using jh (bY.dvd_of_dvd_mul_right cf) ((iE _).pow e).ne_zero
 have ex:x=min E F:=Nat.min_eq_right (aL (1,0) (0,1) T _ (m-1) m 1 o r u V W
  (iz (iz (kZ _ (hI _ _)) _) _) (iz (iz (kZ _ (ms1_W _ _)) _) _) (by rw[R,eF (U (1,0)^_)]))
 have ey:y=min H J:=Nat.min_eq_right (aL (0,1) (1,0) T _ m (m-1) 1 r o u (mt ms1_E V) Y
  (iz (iA (kZ _ (hI _ _)) _) _) (iz (iA (kZ _ (ms1_W _ _)) _) _)
  (by rw[R,eG (U (1,0)^_),eF (U (0,1)^_)]))
 have ez:z=min K M:=Nat.min_eq_right (aL T (1,0) (0,1) _ 1 (m-1) m u o r (mt ms1_E W)
  (mt ms1_E Y) (iA (kZ _ (hI _ _)) _) (iA (kZ _ (ms1_W _ _)) _) (by rw[R,eG (_*_)]))
 have x0:x≤m-1:=hI _ _;have y0:y≤m:=hI _ _;have z0:z≤1:=hI _ _
 have sm:m-1+m+1=2*m:=by rw[add_right_comm,ms1_u B,two_mul]
 have hd:1≤d:=tsub_pos_of_lt (ms1_4 (sm▸ms1_t (ms1_t x0 y0) z0) fun e=>by
   rw[<-sm] at e;have fg:x+y=m-1+m:=le_antisymm (ms1_t x0 y0) (ms1_lr (e▸ms1_k0 z0 _))
   have qx:x=m-1:=le_antisymm x0 (ms1_lr (fg▸ms1_k0 y0 _))
   have qy:y=m:=add_left_cancel (qx▸fg);have qz:z=1:=add_left_cancel (fg▸e)
   have h0 (w:lj) (v:ℕ) (p:0 < v) (k:v=ms1_w Z a4 aD aB w):ol w Z\/ol w a4:=by
    by_contra h;rw[ms1_w,if_neg (not_or.mp h).1,if_neg (not_or.mp h).2] at k;exact p.ne' k
   exact ms1_J b5 b4 V W Y (h0 _ _ (gB (tsub_pos_of_lt hm) (qx▸ex▸hI E F)) u1)
    (h0 _ _ (gB (gB Nat.zero_lt_two hm) (qy▸ey▸hI H J)) y1)
    (h0 _ _ (gB zero_lt_one (qz▸ez▸hI K M)) z1))
 let G:=U (1,0)^x*U (0,1)^y*U T^z;let b0:=ms1_b m x y z t
 have bc {c a b e p q O L} (p0:x≤a) (q1:y≤b) (k:z≤e):
  C c*(U (1,0)^a*U (0,1)^b*U T^e*(U O^i p O*U L^i q L))=G*b0 c a b e p q O L:=by
  conv_lhs=>rw[<-hO p0,<-hO q1,<-hO k]
  simp only[G,b0,ms1_b,T,U,i,pow_add];ring
 have bJ:=aZ.trans (bc (ex▸hI _ _) (ey▸hI _ _) (ez▸hI _ _))
 have bI:=aY.trans (bc (ex▸ms1_W _ _) (ey▸ms1_W _ _) (ez▸ms1_W _ _))
 have bH:A=G*b0 l (m-1) m 1 0 0 (1,0) (1,0):=R.trans (by
  simpa only[i,ite_self,pow_zero,eo] using @bc l (m-1) m 1 0 0 (1,0) (1,0) x0 y0 z0)
 have j (w:lj) (k:ℕ):(U w^k).Monic:=(iE _).pow k
 have cn:G≠0:=(((j _ _).mul (j _ _)).mul (j _ _)).ne_zero
 have bg {P c a b e p q O L} (hc:c≠0) (hP:P=G*b0 c a b e p q O L) (hD:P.natDegree=2*m):
  (b0 c a b e p q O L).natDegree=d:=by
  have nz:b0 c a b e p q O L≠0:=gq (C_ne_zero.mpr hc) (((((j _ _).mul (j _ _)).mul (j _ _)).mul
   ((j _ _).mul (j _ _))).ne_zero)
  rw[hP,ib cn nz,((j _ _).mul (j _ _)).natDegree_mul (j _ _),(j _ _).natDegree_mul (j _ _),
   c6,c6,c6,jU,jU,jU,eo,eo,eo] at hD;exact Nat.eq_sub_of_add_eq' hD
 have D0 (w:lj) (k:ℕ) (h:w.1+w.2*t≠0):I w^k≠0:=gr k fun e=>
  ms1_2.symm (by have q:=(s w h).2;rwa[e,aC] at q)
 have bi {c O L p q} (hc:c≠0) (he:p+q=2*m) (a:O.1+O.2*t≠0) (b:L.1+L.2*t≠0):
  (C c*I O^p*I L^q).natDegree=2*m:=by
  rw[ib (gq (C_ne_zero.mpr hc) (D0 _ _ a)) (D0 _ _ b),gl hc,c6,c6,(s _ a).2,(s _ b).2,eo,eo,he]
 have dA:=bg h1 bJ (bi cj ha f n4');have dB:=bg h2 bI (bi ci hb n5' n6')
 have dH:=bg bl bH (by rw[ib (gq (D0 _ _ o) (D0 _ _ r)) (D0 _ _ u),ib (D0 _ _ o) (D0 _ _ r),c6,c6,
  c6,(s _ o).2,(s _ r).2,(s _ u).2,eo,eo,eo,sm])
 exact⟨ex,ey,ez,hd,ms1_o0 B hd ex ey ez r u f n4' n5' n6' nt h1 h2 bl dA dB dH
  (gv cn (by change G*(b0 _ _ _ _ _ _ _ _+b0 _ _ _ _ _ _ _ _)=_;rw[eI,<-bJ,<-bI,<-bH,aO]))⟩
private lemma op (pt : lm → ℂ) (g : lm → lf) (F : lf) :
 MvPolynomial.eval pt (fX g F) =MvPolynomial.eval (fun i=>MvPolynomial.eval pt (g i)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[ms1_A,de,j1,j1]
 | add _ _ hP hQ=>rw[ms1_C,ms1_H,ms1_H,hP,hQ]
 | mul_X _ _ hP=>rw[ms1_B,ms1_o,ms1_o,hP,da,j2]
private lemma ms1_D {A : Type*} [CommSemiring A] [Algebra ℂ A] (f : lm -> A) (g : lm -> lf)
 (F : lf) : fX f (fX g F)=fX (fun i=>fX f (g i)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>rw[ms1_A,de,ms1_A,ms1_A]
 | add _ _ hP hQ=>rw[ms1_C,ef,ef,hP,hQ]
 | mul_X _ _ hP=>rw[ms1_B,eh,eh,hP,da,da]
private lemma ms1_c (g : lm -> lf) (P : lg) (w : lj) :
 fX g (P.aeval (ms1_v w))=P.aeval (fT w.1*g 0+fT w.2*g 1):=by
 rw[cT,cT];simp only[map_sum,eO,de,ms1_B,map_pow,ms1_C,ms1_A,da]
private lemma ms1_d (G : lf) (L O o h : lg) :
 G=L.aeval (fW 0)*O.aeval (fW 1)+o.aeval (fW 0)*h.aeval (fW 1)->∀ri ci:Fin 3->ℕ,
 (of fun a b : Fin 3=>ms1_f (n4 (ri a) (ci b)) G).det=0:=
 fun hG ri ci=>ms1_Z fun a3=>let M:Matrix (Fin 3) (Fin 3) ℂ:=fun a b=>ms1_f (n4 (ri a) (ci b)) G
  Nat.not_succ_le_self 2 (nv M (fun w hw=>by
   have r:=gH (fun x=>vecMul x M⁻¹) hw;rwa[az,eX,jo M (iy a3),ay] at r)
   (fun r a=>(![L,o] r).coeff (ri a)) (fun r b=>(![O,h] r).coeff (ci b)) fun a b=>by
    dsimp only[M,ms1_f];rw[hG,mv_ca,n6,n6,Fin.sum_univ_two];rfl)
private def ot : lf :=fT 12*fX
  ![fW 0-fT 1,fW 1-fT (3/2:ℂ)]
  (n8 2)
private lemma ms1_6 {F : Type} [Field F] [CharZero F] (z : F) : (nO F 0).eval z=1/\
 (nO F 1).eval z=z+1/\(nO F 2).eval z=(z+2)*(z+1)/2/\(nO F 3).eval z=(z+3)*(z+2)*(z+1)/6/\
 (nO F 4).eval z=(z+4)*(z+3)*(z+2)*(z+1)/24:=by
 simp only[nO,lM,Nat.factorial,dK,dL,dW,dV,dX,eval_comp,cy,cz,cx,eval_C,eval_X,cG]
 exact⟨by rw[inv_one,eo],by rw[eo,dV,inv_one,en,en,cs],by ring,by ring,by ring⟩
private lemma ou :
 ot =fT 3*fW 0^2*fW 1^2 - fT 2*fW 0*fW 1^3 - fT (3/4:ℂ)*fW 0^2 +fT (25/2:ℂ)*fW 0*fW 1 -
  fT 6*fW 1^2 - fT 6*fW 0 +fT (27/2:ℂ):=by
 refine gu (nN _ 0 0 fun a b _ _=>?_)
 simp only[ms1_9,sub_eq_zero,ot,n8,dH,dI,ev,ms1_o,ms1_H,map_pow,j1,j2,op,n9,Nat.reduceAdd,
  ms1_0,ms1_1,(ms1_6 _).1,(ms1_6 _).2.1,(ms1_6 _).2.2.1,(ms1_6 _).2.2.2.1];ring
private lemma ms1_Q {K : Type*} [Field K] [CharZero K] (m p q : ℕ) (a b c d r s : K) :
 r≠0->a*d≠b*c->p < q->q≤2*m->a≠0->c≠0->∀Q:Polynomial K,
 C r*(C a+C b*X)^p*(C c+C d*X)^(2*m-p)+C s*(C a+C b*X)^q*(C c+C d*X)^(2*m-q)=X^2*Q->False:=by
 intro hr hn e hq ha hc Q hQ;let A:=C a+C b*X;let B:=C c+C d*X;let F:=C r*B^(q-p)+C s*A^(q-p)
 have H:A^p*B^(2*m-q)*F=X^2*Q:=by
  rw[<-hQ];change A^p*B^(2*m-q)*_=C r*A^p*B^(2*m-p)+C s*A^q*B^(2*m-q);dsimp only[F];clear_value A B
  rw[eI];exact congrArg₂ (·+·) (by rw[<-Nat.sub_add_sub_cancel hq (iq e),pow_add];ac_rfl)
   (by rw[show A^q=A^(q-p)*A^p by rw[<-pow_add,ms1_u (iq e)]];ac_rfl)
 have nx:a^p*c^(2*m-q)≠0:=gq (gr _ ha) (gr _ hc);have j:r*c^(q-p)+s*a^(q-p)=0:=ae (gR (by
  have k0:=gH (eval 0) H
  simpa only[A,B,F,cx,cy,cC,eval_C,eval_X,ms1_V,eu,zero_pow ms1_r,ms1_T] using k0)) nx
 have dF:(derivative F).eval 0=((q-p:ℕ):K)*(r*c^(q-p-1)*d+s*a^(q-p-1)*b):=by
  simp only[F,A,B,derivative_add,aQ,derivative_pow,derivative_C,derivative_X,ms1_T,ev,eo,cy,cx,
   cC,eval_C,eval_X,ms1_V,eu];ring
 have ca:r*c^(q-p-1)*d+s*a^(q-p-1)*b=0:=ae (gR (ae (gR (by
  have f:=gH (fun P=>(derivative P).eval 0) H
  simp only[aQ,derivative_pow,derivative_X,eo,cy,cx,dF] at f
  simpa only[A,B,F,cy,cx,cC,eval_C,eval_X,ms1_V,eu,ev,j,Nat.reduceSub,pow_one,
   zero_pow ms1_r,ms1_T] using f)) nx)) (gn (ms1_h e))
 have u:q-p-1+1=q-p:=ms1_u (tsub_pos_of_lt e);have g:a^(q-p-1)*a=a^(q-p):=by rw[<-cg,u]
 have h:c^(q-p-1)*c=c^(q-p):=by rw[<-cg,u]
 exact sub_ne_zero.mpr hn (ae (gR (show r*c^(q-p)*(a*d-b*c)=0 by
  rw[<-h];trans a*c*(r*c^(q-p-1)*d+s*a^(q-p-1)*b)-b*c*(r*(c^(q-p-1)*c)+s*(a^(q-p-1)*a))
  · ring
  rw[h,g,ca,j,ms1_V,ms1_V,cs])) (gq hr (gr _ hc)))
private lemma ms1_S {m : ℕ} (hm : 2 ≤ m) {u v : lj} (f : u.2 = 0) (hv : v.1 = 0)
 (b c d e : lg) : n8 m=b.aeval (ms1_v u)*c.aeval (ms1_v v)+d.aeval (ms1_v u)*
  e.aeval (ms1_v v)->False:=fun hP=>ny (l:=2) (m:=m) (ip 2) hm (fun i j n=>ms1_m (b.eval (u.1*n))
   (-d.eval (u.1*n))
  (e.eval (v.2*n)) (c.eval (v.2*n)) i j) fun a D=>by
  have q:=gH (ms1_e ![(a 0:ℂ),a 1]) hP;rw[oa m (a 0) (a 1) (D.1 Fin.zero_lt_one) (D.2 1)] at q
  rw[show a=![a 0,a 1] from funext (ms1_s rfl rfl),q];erw[iO]
  dsimp only[ms1_m,Fin.val_zero,Fin.val_one]
  simp only[ms1_H,ms1_o,n9,j1,j2,ms1_0,ms1_1,f,hv,ms1_T,eu,ev];ring
private lemma ms1_G {b : ℂ} {u v : lj} (V : u.1 = 0) (L : v.2 = b * v.1)
 (K : b = -1 / 3 \/ b = -2 / 3) (d e h l : lg)
 (n : n8 2 = d.aeval (ms1_v u) * e.aeval (ms1_v v) +
  h.aeval (ms1_v u) * l.aeval (ms1_v v)) : False:=by
 let m:lf:=fW 0-fT b*fW 1-fT 1;let f:lf:=fW 1-fT (3/2);let H:lf:=fT 12*fX ![m,f] (n8 2)
 have N:H=fX ![fW 0-fT b*fW 1,fW 1] ot:=by
  dsimp only[H];rw[ot,ms1_B,ms1_A,de,ms1_D]
  exact gH (fT 12*·) (gH (fun g=>fX g (n8 2)) (funext (ms1_s
   (by dsimp only[m];rw[ms1_0,ms1_0,map_sub,da,ms1_A,de,ms1_0])
   (by change f=fX _ (fW 1-fT (3/2));rw[map_sub,da,ms1_A,de];rfl))))
 have Q:fT u.1*m+fT u.2*f=fT u.2*fW 1+fT (-3/2*u.2):=by
  dsimp only[f];rw[V,map_zero fT,ms1_T,ev,mul_sub,ms1_l,<-ms1_5,<-map_neg fT]
  congr 2;rw[eG u.2,<-neg_mul,neg_div]
 have S:fT v.1*m+fT v.2*f=fT v.1*fW 0+fT (-v.1-3/2*b*v.1):=by
  dsimp only[m,f];rw[L,mul_sub,mul_sub,mul_sub,<-eF,<-ms1_5,<-ms1_5,<-ms1_5,eG v.1 b,eo,
   sub_add_sub_comm,sub_add_cancel,<-ms1_z6,ms1_l,<-map_neg fT]
  congr 2;rw[neg_add,<-ms1_l,eG (b*v.1),<-eF]
 have w (P:lg) (α γ:ℂ) (k:lm):P.aeval (fT α*fW k+fT γ)=(P.comp (C α*X+C γ)).aeval (fW k):=by
  rw[aeval_comp,ef,ms1_Y,ms1_7,ms1_7,aeval_X]
 let B:=C v.1*X+C (-v.1-3/2*b*v.1);let D:=C u.2*X+C (-3/2*u.2)
 have U:H=(C 12*e.comp B).aeval (fW 0)*(d.comp D).aeval (fW 1)+
  (C 12*l.comp B).aeval (fW 0)*(h.comp D).aeval (fW 1):=by
  dsimp only[H];rw[n,ms1_C,ms1_B,ms1_B,ms1_c,ms1_c,ms1_c,ms1_c]
  simp only[ms1_0,ms1_1,Q,S];rw[w,w,w,w,eI,ms1_Y _ (C 12),ms1_Y _ (C 12),ms1_7,<-eF,<-eF,
   ms1_U _ ((d.comp D).aeval _),ms1_U _ ((h.comp D).aeval _)]
 have M:=ms1_d H _ _ _ _ U (fun a=>a.1) (fun c=>c.1);let g (c:ℂ) (i j:ℕ):lf:=fT c*(fW 0^i*fW 1^j)
 have o:H=g 3 2 2+g (-6*b-2) 1 3+g (3*b^2+2*b) 0 4+g (-3/4) 2 0+g (3/2*b+25/2) 1 1+
  g (-3/4*b^2-25/2*b-6) 0 2+g (-6) 1 0+g (6*b) 0 1+g (27/2) 0 0:=gu (nN _ 0 0 fun x y _ _=>by
  rw[ms1_9,sub_eq_zero,N,op,show (fun i=>ms1_e ![(x:ℂ),y] (![fW 0-fT b*fW 1,fW 1] i))=
   ![(x:ℂ)-b*y,y] from funext (ms1_s (by rw[ms1_0,ms1_0,ms1_9,ms1_o,j1,j2,j2,ms1_0];rfl)
   (by change ms1_e ![(x:ℂ),y] (fW 1)=y;exact j2 1)),ou]
  simp only[g,ms1_H,ms1_9,ms1_o,map_pow,j1,j2,ms1_0,ms1_1];ring)
 have r (c i j p q):ms1_f (n4 p q) (g c i j)=if i=p/\j=q then c else 0:=by
  dsimp only[ms1_f,g];rw[db,df,df,mv_mm,en,
   show jS (0:lm) i+jS 1 j=n4 i j from rfl,dg,mul_ite,eo,ms1_V]
  exact if_congr ⟨n5,fun⟨u,v⟩=>u▸v▸rfl⟩ rfl rfl
 rw[det_fin_three] at M;dsimp only[of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,ms1_f] at M
 simp only[o,mv_ca,r,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
  ev,eu] at M
 have z:(-27/32:ℂ)*b^3-675/32*b^2+717/16*b+450=0:=by rw[<-M];ring
 rcases K with rfl|rfl<;>norm_num at z
private lemma ms1_R (u v : lj) (a O : ℕ) (I E : ℂ) : I≠0->u≠(0,0)->¬ol u v->u.1=0->a < O->O≤4->
 ∀c d g i:lg,n8 2=c.aeval (ms1_v u)*d.aeval (ms1_v v)+g.aeval (ms1_v u)*i.aeval (ms1_v v)->
 (∀x y:ℂ,I*(u.1*x+u.2*y)^a*(v.1*x+v.2*y)^(4-a)+E*(u.1*x+u.2*y)^O*(v.1*x+v.2*y)^(4-O)=
  x*y^2*(3*x-2*y))->False:=by
 intro o r D V W H c d g i j m
 have F:u.2≠0:=fun h=>r (gY V h);have l:v.1≠0:=fun h=>D (by rw[ol,V,h,ms1_T,ms1_V])
 have G:v.2≠0:=fun h=>ms1_S (ip 2) h V d c i g (by rw[j,eG (c.aeval _),eG (g.aeval _)])
 let b:=v.2/v.1;have z:b≠0:=jB G l;let p:=I*u.2^a*v.1^(4-a);let q:=E*u.2^O*v.1^(4-O)
 have J:p≠0:=gq (gq o (gr a F)) (gr _ l)
 have s (t:ℂ):p*t^a*(1+b*t)^(4-a)+q*t^O*(1+b*t)^(4-O)=t^2*(3-2*t):=by
  have h:=m 1 t;rw[V,ms1_T,ev,eo,eo,en,show v.1+v.2*t=v.1*(1+b*t) by
   rw[eI,eo,<-eF,j0 _ l],mul_pow,mul_pow,mul_pow,mul_pow] at h;rw[<-h];dsimp only[p,q];ring
 have L (k:ℕ) (hk:k≤a) (N:a≤2):
  C p*X^(a-k)*(1+C b*X)^(4-a)+C q*X^(O-k)*(1+C b*X)^(4-O)=X^(2-k)*(C 3-C 2*X):=
  gv (gr k X_ne_zero) (jL fun t=>by
   have e {n} (w:k≤n):t^k*t^(n-k)=t^n:=by rw[<-pow_add,hO w]
   simp only[cx,cy,cz,cC,eval_C,eval_X,cG];rw[<-eF (t^k),e (gA hk N),<-s t,eI]
   exact congrArg₂ (·+·) (by rw[<-e hk];ring) (by rw[<-e (gA hk W.le)];ring))
 have K:b=-1/3\/b=-2/3:=match a,O,W,H,p,q,J,s,L with
  | 0,_,W,_,_,_,J,s,_=>gZ (J (by
    simpa only[pow_zero,eo,ms1_V,eu,one_pow,zero_pow (iG W),zero_pow ms1_r,ms1_T] using s 0))
  | 1,_,W,_,_,_,J,_,L=>gZ (J (by
    simpa only[Nat.reduceSub,pow_zero,pow_one,cx,cy,cC,eval_C,eval_X,cG,ms1_V,eu,one_pow,eo,
     zero_pow (ms1_h W),ms1_T] using gH (eval 0) (L 1 (ip 1) (kK 1 1))))
  | 2,3,_,_,p,q,_,_,L=>by
    have A (t:ℂ):p*(1+b*t)^2+q*t*(1+b*t)=3-2*t:=by
     simpa only[Nat.reduceSub,pow_zero,pow_one,eo,en,cx,cy,cz,cC,eval_C,eval_X,cG] using
      gH (eval t) (L 2 (ip 2) (ip 2))
    have M:p=3:=by simpa only[ms1_V,eu,one_pow,eo,ms1_T,cs] using A 0
    let f (t):=3*(1+b*t)^2+q*t*(1+b*t)
    have B (t):f t=3-2*t:=by dsimp only[f];nth_rw 1[<-M];exact A t
    have w:q=-(3*b):=ms1_z1 (af (gR (show (q+3*b)*b=0 from gv ms1_r (by
     rw[show 2*((q+3*b)*b)=f 1+f (-1)-6 by dsimp only[f];ring,B,B];ring))) z)
    exact gi (gv (ms1_N 3) (by rw[show 3*b=f 1-3 by dsimp only[f];rw[w];ring,B];ring))
  | 2,4,_,_,p,q,_,_,L=>by
    have A (t:ℂ):p*(1+b*t)^2+q*t^2=3-2*t:=by
     simpa only[Nat.reduceSub,pow_zero,eo,en,cx,cy,cz,cC,eval_C,eval_X,cG] using
      gH (eval t) (L 2 (ip 2) (ip 2))
    have M:p=3:=by simpa only[ms1_V,eu,one_pow,eo,zero_pow ms1_r,ms1_T,cs] using A 0
    exact gh (gv (ms1_N 12) (by
     rw[show 12*b=p*(1+b*1)^2+q*1^2-(p*(1+b*-1)^2+q*(-1)^2) by rw[M];ring,A 1,A (-1)];ring))
  | 3,4,_,_,p,q,_,s,_=>gZ (ms1_N 3 (by
    have P:C p*X*(1+C b*X)+C q*X^2=C 3-C 2*X:=gv (gr 2 X_ne_zero)
     (jL fun t=>by simp only[cx,cy,cz,cC,eval_C,eval_X,cG];rw[<-s t];ring)
    simpa only[cx,cy,cz,cC,eval_C,eval_X,cG,ms1_V,ms1_T,eu,cs,zero_pow ms1_r] using
     (gH (eval 0) P).symm))
  | 2,_+5,_,h,_,_,_,_,_|3,_+5,_,h,_,_,_,_,_|_+4,_+5,_,h,_,_,_,_,_=>gZ (ms1_nw h (ms1_3 5 _))
 exact ms1_G V (jC _ l).symm K c d g i j
private lemma ms1_y0 {m r s : ℕ} {o L : lj} {a b : ℂ} (hm : 2 ≤ m) (ao : o ≠ (0, 0))
 (an : L ≠ (0, 0)) (bz : ¬ol o L) (c aA d f : lg) :
 n8 m=c.aeval (ms1_v o)*aA.aeval (ms1_v L)+d.aeval (ms1_v o)*f.aeval (ms1_v L)->a≠0->b≠0->r < s->
 s≤2*m->(∀x y:ℂ,a*(o.1*x+o.2*y)^r*(L.1*x+L.2*y)^(2*m-r)+b*(o.1*x+o.2*y)^s*(L.1*x+L.2*y)^(2*m-s)=
  x^(m-1)*y^m*(((m+1:ℕ):ℂ)*x-(m:ℂ)*y))->False:=by
 intro g ha hb hr hs W;have cc:o.1=0\/L.1=0:=by
  by_contra h;exact ms1_Q m r s o.1 o.2 L.1 L.2 a b ha bz hr hs (fun k=>h (gh k))
   (fun k=>h (gi k)) (X^(m-2)*(C (↑(m+1):ℂ)-C (m:ℂ)*X)) (jL fun t=>by
    have e:=W 1 t;simp only[cy,cz,cx,cC,eval_C,eval_X,eo,one_pow,en] at e ⊢
    rw[e,show t^m=t^2*t^(m-2) by rw[<-pow_add,hO hm],eF])
 have m2:m=2:=by
  by_contra h2;have cr:o.2=0\/L.2=0:=by
   by_contra h;exact ms1_Q m r s o.2 o.1 L.2 L.1 a b ha (fun e=>bz e.symm) hr hs
    (fun k=>h (gh k)) (fun k=>h (gi k)) (X^(m-3)*(C (↑(m+1):ℂ)*X-C (m:ℂ))) (jL fun t=>by
     have e:=W t 1;simp only[cy,cz,cx,cC,eval_C,eval_X,one_pow,eo] at e ⊢
     rw[eH o.2,eH L.2,e,show t^(m-1)=t^2*t^(m-3) by
      rw[<-pow_add,eH 2,<-Nat.sub_sub m 1 2,
       ms1_u (Nat.le_sub_of_add_le (ms1_4 hm (Ne.symm h2)))],eF])
  rcases cc with y|y<;>rcases cr with x|x
  · exact ao (gY y x)
  · exact ms1_S hm x y aA c f d (by rw[g,eG (c.aeval _),eG (d.aeval _)])
  · exact ms1_S hm x y c aA d f g
  · exact an (gY y x)
 subst m2;rcases cc with y|y
 · exact ms1_R o L r s a b ha ao bz y hr hs c aA d f g fun x y=>by
    simpa only[Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,pow_one,dX] using W x y
 · exact ms1_R L o (4-s) (4-r) b a hb an (mt ms1_E bz) y (Nat.sub_lt_sub_left (gB hr hs) hr)
    (Nat.sub_le 4 r) aA c f d (by rw[g,eG (c.aeval _),eG (d.aeval _)]) fun x y=>by
    have e:=W x y;simp only[Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,pow_one,dX] at e
    rw[Nat.sub_sub_self hs,Nat.sub_sub_self (iq (gB hr hs)),<-e,eH,ms1_U a,ms1_U b]
private lemma oy (m : ℕ) (hm : 2 ≤ m) (o L : lj) (ao : o ≠ (0, 0)) (an : L ≠ (0, 0)) (bz : ¬ ol o L)
 (aD aA aB aw : lg) (bE : n8 m = aD.aeval (fT o.1 * fW 0 + fT o.2 * fW 1) *
   aA.aeval (fT L.1 * fW 0 + fT L.2 * fW 1) + aB.aeval (fT o.1 * fW 0 + fT o.2 * fW 1) *
   aw.aeval (fT L.1 * fW 0 + fT L.2 * fW 1)) :
 False:=by
 let d:=(o.1*L.2-o.2*L.1)⁻¹;have w:(o.1*L.2-o.2*L.1)*d=1:=jD (sub_ne_zero.mpr bz);clear_value d
 have t (u v:ℂ) (h:u=v*((o.1*L.2-o.2*L.1)*d)):u=v:=by rw[h,w,eo]
 let l:lf:=fT (L.2*d)*fW 0+fT (-o.2*d)*fW 1;let n:lf:=fT (-L.1*d)*fW 0+fT (o.1*d)*fW 1
 have K (u v:ℂ) {a b:ℂ} (e1:a*(L.2*d)+b*(-L.1*d)=u) (e2:a*(-o.2*d)+b*(o.1*d)=v):
  fT a*l+fT b*n=fT u*fW 0+fT v*fW 1:=by
  dsimp only[l,n];rw[eI,eI,<-eF,<-eF,<-eF,<-eF,<-ms1_5,<-ms1_5,<-ms1_5,<-ms1_5,add_add_add_comm,
   <-add_mul,<-add_mul,<-ms1_z6,<-ms1_z6,e1,e2]
 have N:fT o.1*l+fT o.2*n=fW 0:=by
  rw[K 1 0 (t _ 1 (by ring)) (by ring),map_one fT,map_zero fT,en,ms1_T,eu]
 have O:fT L.1*l+fT L.2*n=fW 1:=by
  rw[K 0 1 (by ring) (t _ 1 (by ring)),map_zero fT,map_one fT,ms1_T,en,ev]
 let G:lf:=fX ![l,n] (n8 m)
 have Q:G=aD.aeval (fW 0)*aA.aeval (fW 1)+aB.aeval (fW 0)*aw.aeval (fW 1):=by
  dsimp only[G];rw[bE,ms1_C,ms1_B,ms1_B,ms1_c,ms1_c,ms1_c,ms1_c];simp only[ms1_0,ms1_1,N,O]
 have F (x y:ℂ):fX ![C (o.1*x+o.2*y)*X,C (L.1*x+L.2*y)*X] G=fX ![C x*X,C y*X] (n8 m):=by
  have p (a b):fX ![C (o.1*x+o.2*y)*X,C (L.1*x+L.2*y)*X] (fT a*fW 0+fT b*fW 1)=
   C (a*(o.1*x+o.2*y)+b*(L.1*x+L.2*y))*X:=by
   rw[ef,eh,eh,ms1_A,ms1_A,da,da,ms1_0,ms1_1,ms1_0,algebraMap_eq,<-eF,<-eF,
    <-C_mul,<-C_mul,<-add_mul,<-C_add]
  dsimp only[G];rw[ms1_D];exact gH (fun g=>fX g (n8 m)) (funext (ms1_s
   (by rw[ms1_0,ms1_0,p];exact gH (C ·*X) (t _ x (by ring)))
   (by change fX _ n=C y*X;rw[p];exact gH (C ·*X) (t _ y (by ring)))))
 clear_value l n G;have V (i j:ℕ) (W:2*m < i+j):ms1_f (n4 i j) G=0:=by
  have Y:ob (i+j) G=0:=gu (nN _ 0 0 fun a b _ _=>by
   rw[ms1_9,map_zero,cs,<-od,show ![C (a:ℂ)*X,C (b:ℂ)*X]=![C (o.1*((L.2*a-o.2*b)*d)+
    o.2*((-L.1*a+o.1*b)*d))*X,C (L.1*((L.2*a-o.2*b)*d)+L.2*((-L.1*a+o.1*b)*d))*X] from
    funext (ms1_s (gH (C ·*X) (t _ a (by ring)).symm) (gH (C ·*X) (t _ b (by ring)).symm)),F,od,
    oi m (i+j) W,map_zero])
  have Z:=gH (ms1_f (n4 i j)) Y
  simp only[ob,dc,eF,db,df,mv_mm,en,dg,mv_c0] at Z;
   rw[io i] at Z
  · rw[add_tsub_cancel_left] at Z
    simpa only[show jS (0:lm) i+jS 1 j=n4 i j from rfl,↓reduceIte,eo] using Z
  · intro k _ h;change _*(if n4 k (i+j-k)=n4 i j then 1 else 0)=0
    rw[if_neg (fun e=>h (n5 e).1),ms1_V]
  · exact fun h=>gZ (h (gQ (jN (kK i j))))
 let c:ℕ->ℂ:=fun i=>ms1_f (n4 i (2*m-i)) G;let f:=(range (2*m+1)).filter fun i=>c i≠0
 have R:f.card≤2:=by
  by_contra h;let⟨T,b8,U⟩:=exists_subset_card_eq (not_le.mp h);let X':=T.orderIsoOfFin U
  have M:=ms1_d G aD aA aB aw Q (fun a=>(X' a).1) (fun b=>2*m-(X' b).1);rw[jq fun a b s=>by
   have q:=Nat.le_of_lt_succ (je (iJ (b8 (X' b).2)).1)
   exact V _ _ ((hO q).symm.trans_lt (Nat.add_lt_add_right (X'.strictMono s) _))] at M
  exact prod_ne_zero_iff.mpr (fun a _=>(iJ (b8 (X' a).2)).2) M
 let u:ℂ:=↑(m.factorial*(m+1).factorial);have v:u≠0:=gn (gq (go m) (go (m+1)))
 have A (x y:ℂ):(∑i∈f,u*c i*(o.1*x+o.2*y)^i*(L.1*x+L.2*y)^(2*m-i))=
  x^(m-1)*y^m*(↑(m+1)*x-(m:ℂ)*y):=by
  have q:=gH (fun P=>P.coeff (2*m)) (F x y);rw[od,od,oj m (ms1_k5 hm)] at q
  simp only[ob,map_sum,ms1_o,map_pow,j1,j2,ms1_0,ms1_1] at q
  simp_rw[eF u,<-fr];rw[sum_subset (filter_subset _ _) fun i hi h=>by
   rw[not_not.mp fun k=>h (iK ⟨hi,k⟩),ms1_T,ms1_T]];dsimp only[c,ms1_f];rw[q,<-eF,jD v,en]
 clear_value u;have S:f.card=2:=by
  rcases h0:f.card with _|_|_|k;on_goal 4=>exact gZ (ms1_nw (h0▸R) (ms1_3 3 k))
  · have:=A 1 1;rw[card_eq_zero.mp h0,sum_empty] at this
    simp only[one_pow,eo,bR,dV,add_sub_cancel_left] at this;exact gZ (ms1_2 this.symm)
  · let⟨p,hp⟩:=card_eq_one.mp h0
    exact gZ (ms1_a (r:=1) hm (gq v (iJ (hp▸mem_singleton_self p:p∈f)).2) ao an fun x y=>by
     simpa only[hp,sum_singleton,en] using A x y)
  · rfl
 let⟨p,q,H,B⟩:=card_eq_two.mp S
 have D:=iJ (B▸mem_insert_self p {q});have E:=iJ (B▸mem_insert_of_mem (mem_singleton_self q))
 have J (x y:ℂ):u*c p*(o.1*x+o.2*y)^p*(L.1*x+L.2*y)^(2*m-p)+
  u*c q*(o.1*x+o.2*y)^q*(L.1*x+L.2*y)^(2*m-q)=x^(m-1)*y^m*(↑(m+1)*x-(m:ℂ)*y):=by
  have z:=A x y;rwa[B,sum_pair H] at z
 exact(ij H).elim
  (fun h=>ms1_y0 hm ao an bz aD aA aB aw bE (gq v D.2) (gq v E.2) h (Nat.le_of_lt_succ (je E.1)) J)
  fun h=>ms1_y0 hm ao an bz aD aA aB aw bE (gq v E.2) (gq v D.2) h (Nat.le_of_lt_succ (je D.1))
   fun x y=>by rw[eH];exact J x y
private lemma oz (f g : lg) (o O : lj)
 (a8 : (o.1.im = 0 ∧ o.2.im = 0 ∧ O.1.im = 0 ∧ O.2.im = 0) ∨ True) :
 let a7:=f.aeval (fT o.1*fW (0:lm) +fT o.2*fW 1) *g.aeval (fT O.1*fW 0+fT O.2*fW 1)
 ∃(f' g':lg) (U V:lj),U≠(0,0)/\V≠(0,0) /\ ¬ol U V /\((o.1.im=0/\o.2.im=0/\O.1.im=0/\O.2.im=0) ->
   U.1.im=0/\U.2.im=0/\V.1.im=0/\V.2.im=0) /\
  a7=f'.aeval (fT U.1*fW 0 +fT U.2*fW 1) *g'.aeval (fT V.1*fW 0 +fT V.2*fW 1):=
 let _:=a8;let⟨n1,n2,_,j1,_,_⟩:=ms1_K 1 (ip 1);let zi:=Complex.zero_im;let oi:=Complex.one_im
 have a0 (U:lj) (a:U≠(0,0)):∃V:lj,V≠(0,0)/\¬ol U V/\V.1.im=0/\V.2.im=0:=
  if h:U.1=0 then ⟨(1,0),n1,fun k=>a (gY h (ms1_L.mp (ms1_E k))),oi,zi⟩
  else ⟨(0,1),n2,fun k=>h (ms1_O.mp (ms1_E k)),zi,oi⟩
 have L (P:lg):P.aeval (ms1_v (0,0))=fT (P.eval 0):=by
  dsimp only[ms1_v];rw[map_zero fT,ms1_T,ms1_T,eu,aeval_def,eval₂_at_zero,
   <-coeff_zero_eq_eval_zero];rfl
 if a5:o=(0,0) then
  if a6:O=(0,0) then ⟨C (f.eval 0*g.eval 0),1,(1,0),(0,1),n1,n2,j1,fun _=>⟨oi,zi,zi,oi⟩,
   by change f.aeval (ms1_v o)*g.aeval (ms1_v O)=_;rw[a5,a6,L,L,ms1_I,eo,ms1_7,ms1_5]⟩
  else let⟨V,hV,p,v⟩:=a0 O a6;⟨C (f.eval 0)*g,1,O,V,a6,hV,p,fun Z=>⟨Z.2.2.1,Z.2.2.2,v⟩,
   by change f.aeval (ms1_v o)*_=_;rw[a5,L,ms1_I,eo,ms1_Y,ms1_7]⟩
 else if a6:O=(0,0) then let⟨V,hV,p,v⟩:=a0 o a5
  ⟨f*C (g.eval 0),1,o,V,a5,hV,p,fun Z=>⟨Z.1,Z.2.1,v⟩,
   by change _*g.aeval (ms1_v O)=_;rw[a6,L,ms1_I,eo,ms1_Y,ms1_7]⟩
 else if p:ol o O then let⟨c,_,hc⟩:=(om a5 a6).mp p;let⟨V,hV,q,v⟩:=a0 o a5
  ⟨f*g.comp (C c*X),1,o,V,a5,hV,q,fun Z=>⟨Z.1,Z.2.1,v⟩,by
   rw[hc,ms1_I,eo,ms1_Y,aeval_comp,ms1_Y,ms1_7,aeval_X,eI,<-eF,<-eF,<-ms1_5,<-ms1_5]⟩
 else ⟨f,g,o,O,a5,a6,p,id,rfl⟩
private lemma ms1_i (d : ℕ) (f g : lg) (U V : lj) (x y : ℂ) : f.natDegree+g.natDegree≤d->
 ms1_e ![x,y] (ob d (f.aeval (ms1_v U)*g.aeval (ms1_v V)))=
 if f≠0/\g≠0/\f.natDegree+g.natDegree=d then
  f.leadingCoeff*g.leadingCoeff*(U.1*x+U.2*y)^f.natDegree*(V.1*x+V.2*y)^g.natDegree else 0:=
 fun bg=>(oh d f g U.1 U.2 V.1 V.2 x y).trans (if k:f≠0/\g≠0/\f.natDegree+g.natDegree=d then
  (if_pos k).symm▸(io (f.natDegree,g.natDegree) (fun⟨a,b⟩ m r=>
   if ha:f.natDegree < a then by rw[gk ha,ms1_T,ms1_T]
   else by rw[gk (p:=g) (Nat.lt_of_add_lt_add_left (show a+g.natDegree < a+b by
     rw[iL m,<-k.2.2];exact Nat.add_lt_add_right (ms1_4 (not_lt.mp ha)
      fun h=>r (gY h (add_left_cancel (h▸(iL m).trans k.2.2.symm)))) _)),ms1_T,ms1_V])
   fun h=>gZ (h (mem_antidiagonal.mpr k.2.2))).trans
   ((mul_mul_mul_comm (f.coeff _) _ (g.coeff _) _).trans (eF _ _ _).symm)
 else (if_neg k).symm▸sum_eq_zero fun⟨a,b⟩ m=>if hf:f=0 then by rw[hf,aG,ms1_T,ms1_T]
  else if hg:g=0 then by rw[hg,aG,ms1_T,ms1_V]
  else if ha:f.natDegree < a then by rw[gk ha,ms1_T,ms1_T]
  else by rw[gk (p:=g) (Nat.lt_of_add_lt_add_left (show a+g.natDegree < a+b by
   rw[iL m];exact gC (ms1_x (not_lt.mp ha) _) (ms1_4 bg fun h=>k ⟨hf,hg,h⟩))),
   ms1_T,ms1_V])
private lemma ms1_p (f : lg) (W U : lj) : W≠(0,0)->U≠(0,0)->ol W U->
 ∃ f' : lg,f'.natDegree=f.natDegree/\(f≠0->f'≠0)/\f.aeval (ms1_v U)=f'.aeval (ms1_v W):=
 fun hW hU a=>let⟨c,O,h⟩:=(om hW hU).mp a;have L:(C c*X).natDegree=1:=by rw[gl O,aE]
 ⟨f.comp (C c*X),by rw[eP,L,eo],fun hf h0=>gm hf (af (gR (by
   have q:=jp (p:=f) (q:=C c*X) (L.symm▸ms1_2)
   rwa[h0,leadingCoeff_zero,c4,c5,leadingCoeff_X,eo,eq_comm] at q)) (gr _ O)),
  by dsimp only[ms1_v];rw[h,aeval_comp,ms1_Y,ms1_7,aeval_X,eI,<-eF,<-eF,<-ms1_5,<-ms1_5]⟩
private lemma oC (m : ℕ) (hm : 2 ≤ m) (a0 O a5 a4 : lg) (o L a3 Z : lj)
 (ah : o ≠ (0, 0)) (a8 : L ≠ (0, 0)) (aI : ¬ ol o L)
 (aw : a3 ≠ (0, 0)) (av : Z ≠ (0, 0)) (b6 : ¬ ol a3 Z) (aL : n8 m =
  a0.aeval (fT o.1 * fW 0 + fT o.2 * fW 1) * O.aeval (fT L.1 * fW 0 + fT L.2 * fW 1) +
  a5.aeval (fT a3.1 * fW 0 + fT a3.2 * fW 1) * a4.aeval (fT Z.1 * fW 0 + fT Z.2 * fW 1)) :
 a0≠0/\O≠0/\a5≠0/\a4≠0 /\a0.natDegree+O.natDegree=2*m/\a5.natDegree+a4.natDegree=2*m:=by
 let Y:=oy m hm
 have f:a0≠0/\O≠0:=⟨fun h=>Y a3 Z aw av b6 a5 a4 0 0 (by rw[aL,h,ms1_X,ms1_T,ev,ms1_X,ms1_T,eu]),
  fun h=>Y a3 Z aw av b6 a5 a4 0 0 (by rw[aL,h,ms1_X,ms1_V,ev,ms1_X,ms1_T,eu])⟩
 have g:a5≠0/\a4≠0:=⟨fun h=>Y o L ah a8 aI a0 O 0 0 (by rw[aL,h,ms1_X,ms1_T,ms1_X,ms1_T]),
  fun h=>Y o L ah a8 aI a0 O 0 0 (by rw[aL,h,ms1_X,ms1_V,ms1_X,ms1_T])⟩
 let j:=a0.natDegree+O.natDegree;let i:=a5.natDegree+a4.natDegree;let D:=max j i
 have t:=gq (gm f.1) (gm f.2);have G:=gq (gm g.1) (gm g.2)
 have w {c U V a b} (hc:c≠0) (hU:U≠(0,0)) (hV:V≠(0,0))
  (K:∀x y:ℂ,c*(U.1*x+U.2*y)^a*(V.1*x+V.2*y)^b=0):=
  ms1_a (r:=0) hm hc hU hV fun x y=>(K x y).trans (ms1_T _).symm
 have H {P Q:Prop} [Decidable P] [Decidable Q] {a b:ℂ} (h:P):ite (P/\Q) a b=ite Q a b:=
  if_congr ⟨And.right,And.intro h⟩ rfl rfl
 have z (d:ℕ) (hd:D≤d) (x y:ℂ):(if j=d then a0.leadingCoeff*O.leadingCoeff*
   (o.1*x+o.2*y)^a0.natDegree*(L.1*x+L.2*y)^O.natDegree else 0)+
  (if i=d then a5.leadingCoeff*a4.leadingCoeff*
   (a3.1*x+a3.2*y)^a5.natDegree*(Z.1*x+Z.2*y)^a4.natDegree else 0)=ms1_e ![x,y] (ob d (n8 m)):=by
  have u:=gH (fun F=>ms1_e ![x,y] (ob d F)) aL
  rw[oe,ms1_H,ms1_i d a0 O o L x y (gA (gD j i) hd),ms1_i d a5 a4 a3 Z x y (gA (gE j i) hd),
   H f.1,H f.2,H g.1,H g.2] at u;exact u.symm
 have B:D≤2*m:=ms1_Z fun n=>by
  have s (x y:ℂ):=(z D (ip D) x y).trans (by rw[oi m D (lt_of_not_ge n),map_zero])
  have W:j=D:=ms1_Z fun r=>
   have V:i=D:=((max_choice j i).resolve_left fun h=>r h.symm).symm
   w G aw av fun x y=>by have h:=s x y;rwa[if_neg r,if_pos V,ev] at h
  have V:i=D:=ms1_Z fun r=>
   w t ah a8 fun x y=>by have h:=s x y;rwa[if_pos W,if_neg r,eu] at h
  have M (Q:lj) (k:ℕ) (hk:0 < k) (hN:Q=a3/\k=a5.natDegree\/Q=Z/\k=a4.natDegree):ol o Q\/ol L Q:=
   have E:(Q.1*-Q.2+Q.2*Q.1)^k=0:=by rw[mul_neg,eG Q.2,neg_add_cancel,zero_pow (iG hk)]
   have N {U:lj} (h:U.1*-Q.2+U.2*Q.1=0):ol U Q:=by
    rw[ol,<-neg_neg (U.1*Q.2),<-mul_neg,ms1_z1 h,neg_neg]
   (gR (show a0.leadingCoeff*O.leadingCoeff*(o.1*-Q.2+o.2*Q.1)^a0.natDegree*
    (L.1*-Q.2+L.2*Q.1)^O.natDegree=0 by
    have h:=s (-Q.2) Q.1;rw[if_pos W,if_pos V] at h
    exact hN.elim (fun⟨e1,e2⟩=>by rwa[<-e1,<-e2,E,ms1_V,ms1_T,eu] at h)
     fun⟨e1,e2⟩=>by rwa[<-e1,<-e2,E,ms1_V,eu] at h)).imp
    (fun h=>N (gs (ae (gR h) t))) fun h=>N (gs h)
  have T {P:lg} {Q:lj} (S:Q≠(0,0)) (k:0 < P.natDegree->ol o Q\/ol L Q):
   (∃R:lg,P.aeval (ms1_v Q)=R.aeval (ms1_v o))\/(∃R:lg,P.aeval (ms1_v Q)=R.aeval (ms1_v L)):=
   if b:P.natDegree=0 then gh ⟨C (P.coeff 0),by rw[ms1_7];nth_rw 1[h9 b];rw[ms1_7]⟩
   else (k (Nat.pos_of_ne_zero b)).imp (fun h=>let⟨R,_,_,e⟩:=ms1_p P o Q ah S h;⟨R,e⟩)
    fun h=>let⟨R,_,_,e⟩:=ms1_p P L Q a8 S h;⟨R,e⟩
  let J:=Y o L ah a8 aI a0 O;exact(T aw fun d=>M a3 _ d (gh ⟨rfl,rfl⟩)).elim (fun⟨p,ep⟩=>
   (T av fun d=>M Z _ d (gi ⟨rfl,rfl⟩)).elim
    (fun⟨q,eq⟩=>J (p*q) 1 (by rw[aL,ep,eq,ms1_Y,ms1_I,eo])) fun⟨q,eq⟩=>J p q (by rw[aL,ep,eq]))
   fun⟨p,ep⟩=>(T av fun d=>M Z _ d (gi ⟨rfl,rfl⟩)).elim
    (fun⟨q,eq⟩=>J q p (by rw[aL,ep,eq,eG (p.aeval _)]))
    fun⟨q,eq⟩=>J 1 (p*q) (by rw[aL,ep,eq,ms1_Y,ms1_I,en])
 have v (x y:ℂ):=(z (2*m) B x y).trans (oj m (ms1_k5 hm) x y);have W:j=2*m:=ms1_Z fun A=>
  if l:i=2*m then ms1_a hm G aw av fun x y=>by have h:=v x y;rwa[if_neg A,if_pos l,ev] at h
  else gW (gn (gq (go m) (go (m+1)))) (by
   have h:=v 1 1;rw[if_neg A,if_neg l,eu,one_pow,one_pow,en,en,eo,eo,bR,dV,add_sub_cancel_left,eo]
    at h
   exact h.symm)
 exact⟨f.1,f.2,g.1,g.2,W,ms1_Z fun l=>ms1_a hm t ah a8 fun x y=>by
  have h:=v x y;rwa[if_pos W,if_neg l,eu] at h⟩
private lemma oD (o O b L Z u v : ℂ) (e : ℕ)
 (a6 : O ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0) (he1 : 1 ≤ e) (he3 : e ≤ 3) (h : ∀ t : ℂ,
  o * (1 + b * t) ^ 3 + O * t ^ e * (L + Z * t) ^ (3 - e) = u + v * t) :
 o=u /\((e=2/\L≠0/\b=v/(3*u)/\Z=(v/(9*u))*L /\O*L= -(v^2)/(3*u)) \/
  (e=1/\L≠0/\b=4*v/(3*u)/\Z=(8*v/(9*u))*L /\O*L^2= -3*v)):=by
 let _:=a6;have a:o=u:=by simpa only[ms1_V,eu,one_pow,eo,zero_pow (iG he1),ms1_T] using h 0
 refine⟨a,?_⟩;have g:3*u≠0:=gq (ms1_N 3) hu;have m:9*u≠0:=gq (ms1_N 9) hu
 have l {p q r:ℂ} (w:∀t,p*t+q*t^2+r*t^3=0):p=0/\q=0/\r=0:=by
  let f (t):=p*t+q*t^2+r*t^3;change ∀t,f t=0 at w
  have n:q=0:=gv ms1_r (by rw[show 2*q=f 1+f (-1) by ring,w 1,w (-1),eu,ms1_V])
  have s:r=0:=gv (ms1_N 6) (by rw[show 6*r=f 2-2*f 1-2*q by ring,w 2,w 1,n,ms1_V,cs,cs,ms1_V])
  exact⟨by rw[show p=f 1-q-r by ring,w 1,n,s,cs,cs],n,s⟩
 have H (t):=sub_eq_zero.mpr (a▸h t);rcases e with _|_|_|_|e
 · cases he1
 · let⟨c,i,j⟩:=l (p:=3*u*b+O*L^2-v) (q:=3*u*b^2+2*O*L*Z) (r:=u*b^3+O*Z^2)
    fun t=>by rw[<-H t];ring
   have p:O*L^2=v-3*u*b:=eq_sub_of_add_eq' (gS c);have q:=ms1_z0 i
   have k:3*u*b=4*v:=gS (ae (gR (show u*b^3*(3*u*b-4*v)=0 by
    have z:4*(O*L^2)*(O*Z^2)-(2*O*L*Z)^2=0:=by ring
    rw[q,p,ms1_z0 j] at z;rw[<-z];ring)) (gq hu (gr 3 hb)))
   have d:O*L^2=-3*v:=by rw[p,k];ring
   have z:9*u*Z=8*v*L:=gv (gq ms1_r hv) (by
    rw[show 2*v*(9*u*Z)=-3*u*(2*(O*L^2)*Z) by rw[d];ring,
     show 2*(O*L^2)*Z=L*(2*O*L*Z) by ring,q,show -3*u*(L*-(3*u*b^2))=(3*u*b)^2*L by ring,k];ring)
   exact gi ⟨rfl,fun r=>gq (ms1_N 3) hv (neg_eq_zero.mp
    (by rwa[r,sq,ms1_T,ms1_V,neg_mul,eq_comm] at d)),(jE g).mpr (eG (3*u) b▸k),
    by rw[div_mul_eq_mul_div,jE m,eG];exact z,d⟩
 · let⟨c,i,j⟩:=l (p:=3*u*b-v) (q:=3*u*b^2+O*L) (r:=u*b^3+O*Z) fun t=>by rw[<-H t];ring
   have k:3*u*b=v:=gS c;have d:3*u*(O*L)=-v^2:=by rw[ms1_z0 i,<-k];ring
   have z:9*u*Z=v*L:=gv (gr 2 hv) (by
    rw[show v^2*(9*u*Z)=-9*u*(3*u*(O*L)*Z) by rw[d];ring,
     show 3*u*(O*L)*Z=3*u*L*(O*Z) by ring,ms1_z0 j,
     show -9*u*(3*u*L*-(u*b^3))=(3*u*b)^3*L by ring,k];ring)
   exact gh ⟨rfl,fun r=>gr 2 hv (neg_eq_zero.mp (by rwa[r,ms1_V,ms1_V,eq_comm] at d)),
    (jE g).mpr (eG (3*u) b▸k),by rw[div_mul_eq_mul_div,jE m,eG];exact z,
    (jE g).mpr (eG (3*u) (O*L)▸d)⟩
 · let⟨_,c,_⟩:=l (p:=3*u*b-v) (q:=3*u*b^2) (r:=u*b^3+O) fun t=>by rw[<-H t];ring
   exact gZ (gq g (gr 2 hb) c)
 · exact gZ (ms1_nw he3 (ms1_3 4 e))
private lemma ms1_p0 {F : Type} [Field F] [CharZero F] {g Z O L : Polynomial F} {b y z : F}
 {e : ℕ} : 1≤e->g.natDegree=3->Z.natDegree=3->O.natDegree=3+e->L.natDegree=3-e->g.coeff 3=1->
 O.coeff (3+e)=1->Z.coeff 3=4->(∀d (x:F),3≤d->d≤5->(∑i∈range (d+1),
  (g.coeff i*(Z.coeff (d-i)*(x+b)^(d-i))+O.coeff i*(L.coeff (d-i)*(y*x+z)^(d-i))))=
  (if d=4 then -4*x^3+39*x^2-25*x+3/4 else 0)+(if d=3 then -36*x^2+12 else 0))->
 ((e=2/\b=-1/4/\z=-1/12*y/\L.coeff 1*y=-3/4)\/
  (e=1/\y≠0/\b=-1/\z=-2/3*y/\L.coeff 2*y^2=9))->False:=by
 intro D s m u v E av G S H;let A:=g.coeff;let B:=Z.coeff;let P:=O.coeff;let R:=L.coeff
 have V (t:ℕ->F):(∑i∈range 4,t i)=t 0+t 1+t 2+t 3:=by rw[dH,dH,dH,dH,dI,ev]
 have o {Q:Polynomial F} {d k} (h:Q.natDegree=d) (lt:d < k):Q.coeff k=0:=gk (h▸lt)
 have M:=o s (hC 3);have N:=o m (hC 3);have W {k} (h:3≤k):L.coeff k=0:=
  gk (gC v.le (gB (Nat.sub_lt (Nat.succ_pos 2) D) h))
 have J (x):4*A 2*(x+b)^3+B 2*(x+b)^2+P 3*(R 2*(y*x+z)^2)+P 4*(R 1*(y*x+z))+P 5*R 0=0:=by
  have h:=S 5 x (kK 3 2) (ip 5);rw[dH,dH,V,if_neg (by rintro⟨⟩),if_neg (by rintro⟨⟩),
   o m (kK 4 1),N,G,E,M,o s (kK 4 1),W (kK 3 2),W (kK 3 1),W (ip 3),eu] at h;rw[<-h];ring
 have T {a c p q:F} (w:∀t,4*a*t^3+c*t^2+p*t+q=0):a=0/\c=0/\p=0/\q=0:=by
  let f (t):=4*a*t^3+c*t^2+p*t+q;change ∀t,f t=0 at w
  have d:q=0:=by simpa only[f,zero_pow ms1_r,zero_pow (Nat.succ_ne_zero 2),ms1_V,ev] using w 0
  have i:c=0:=gv ms1_r (by rw[show 2*c=f 1+f (-1)-2*q by ring,w 1,w (-1),d,ms1_V,eu,cs])
  have j:a=0:=gv (ms1_q 24) (by
   rw[show 24*a=f 2-2*f 1-2*c+q by ring,w 2,w 1,i,d,ms1_V,cs,cs,eu,ms1_V])
  exact⟨j,i,by rw[show p=f 1-4*a-c-q by ring,w 1,j,i,d,ms1_V,cs,cs,cs],d⟩
 rcases H with ⟨rfl,q,n,l⟩|⟨rfl,U,q,n,l⟩
 · have c:R 2=0:=o v (hC 1);have I (t):R 1*(y*t+z)=-3/4*(t-1/12):=by rw[n,<-l];ring
   let⟨a,_,d,_⟩:=T (a:=A 2) (c:=B 2) (p:=-3/4*P 4) (q:=R 0-1/8*P 4)
    fun t=>by have h:=J (t+1/4);rw[c,show P 5=1 from av,I,q] at h;rw[<-h];ring
   have k:P 4=0:=(gR d).resolve_left (by norm_num);let r (x:F):=-4*x^3+39*x^2-25*x+3/4
   dsimp only[A,P,R] at a c k I;have K (x):4*A 1*(x-1/4)^3+B 1*(x-1/4)+-3/4*P 3*(x-1/12)=r x:=by
    have h:=S 4 x (kK 3 1) (hC 4).le;rw[dH,V,if_pos rfl,if_neg (by rintro⟨⟩),N,G,a,E,M,
     W (kK 3 1),W (ip 3),c,k,pow_one,pow_one,I,q,eu] at h;dsimp only[r];rw[<-h];ring
   have w:(0:F)=r (5/4)+r (-3/4)-2*r (1/4):=by rw[<-K (5/4),<-K (-3/4),<-K (1/4)];ring
   dsimp only[r] at w;norm_num at w
 · have I (t):R 2*(y*t+z)^2=9*(t-2/3)^2:=by rw[n,<-l];ring
   let⟨a,c,p,d⟩:=T (a:=A 2) (c:=B 2+9*P 3) (p:=6*P 3+R 1*y) (q:=P 3+1/3*(R 1*y)) fun t=>by
    have h:=J (t+1);rw[show P 4=1 from av,show P 5=0 from o u (hC 4),I,q,n] at h;rw[<-h];ring
   have k:P 3=0:=gv (ms1_q 3) (by
    rw[show 3*P 3=6*P 3+R 1*y-3*(P 3+1/3*(R 1*y)) by ring,p,d,ms1_V,cs])
   rw[k] at c p;simp only[ms1_V,ev,eu] at c p;dsimp only[A,B,P,R] at a c p k I
   let r (x:F):=-36*x^2+12;have K (x):4*A 0*(x-1)^3+B 0+9*P 1*(x-2/3)^2=r x:=by
    have h:=S 3 x (ip 3) (kK 3 2);rw[V,if_neg (by rintro⟨⟩),if_pos rfl,G,c,a,E,W (ip 3),
     af (gR p) U,k,I,q,ev] at h;dsimp only[r];rw[<-h];ring
   have w:(0:F)=7*r 1+r (-1)-8*r 0:=by rw[<-K 1,<-K (-1),<-K 0];ring
   dsimp only[r] at w;norm_num at w
private lemma ms1_P {P Q R S : lg} {U V W Y : lj} : P≠0->R≠0->S≠0->U≠(0,0)->V≠(0,0)->W≠(0,0)->
 Y≠(0,0)->¬ol U V->P.natDegree+Q.natDegree=6->R.natDegree+S.natDegree=6->ol (0,1) U->
 P.natDegree=3->ol (0,1) W->4≤R.natDegree->n8 3=P.aeval (ms1_v U)*Q.aeval (ms1_v V)+
  R.aeval (ms1_v W)*S.aeval (ms1_v Y)->False:=by
 intro q1 p1 p2 q3 q4 p3 p4 q5 q6 p6 q7 q8 p7 hd2 hP0;let⟨z,A9,_,j8,_,_⟩:=ms1_K 1 (ip 1)
 have J:V.1≠0:=fun h=>q5 (by rw[ol,ms1_O.mp q7,h,ms1_T,ms1_V]);let b:=V.2/V.1
 let⟨K,c9,bk,N⟩:=ms1_p P (0,1) U A9 q3 q7
 let⟨ca,c3,_,c0⟩:=ms1_p Q (1,b) V (fun h=>ms1_2 (gH Prod.fst h)) q4 (by rw[ol,en,jC _ J])
 let⟨o,c8,bi,A⟩:=ms1_p R (0,1) W A9 p3 p7
 let f (j:lg) (w:lj):=j.comp (X+C (w.1*(-3/2)+w.2*(-2)))
 have r (j:lg) (w:lj):(f j w).natDegree=j.natDegree:=by rw[eP,eQ,eo]
 have B (j:lg) (w:lj) (hP0:j≠0):f j w≠0:=fun h0=>gm hP0 (by
  have:=jp (p:=j) (q:=X+C (w.1*(-3/2)+w.2*(-2))) (by rw[jU];exact ms1_2)
  dsimp only[f] at h0;rwa[h0,leadingCoeff_zero,(iE _).leadingCoeff,one_pow,eo,eq_comm] at this)
 have mr {P:lg} (Q:lg) (h:P≠0) (U V:lf):∃g Z:lg,g.Monic/\g.natDegree=P.natDegree/\
  Z.natDegree=Q.natDegree/\(Q≠0->Z≠0)/\P.aeval U*Q.aeval V=g.aeval U*Z.aeval V:=
  let k:=gm h;⟨C P.leadingCoeff⁻¹*P,C P.leadingCoeff*Q,by
   rw[Monic,leadingCoeff,gl (gW k),cI,<-leadingCoeff,kW k],gl (gW k),gl k,
   gq (C_ne_zero.mpr k),by rw[ms1_Y,ms1_Y,ms1_7,ms1_7,<-eF,ms1_U _ (P.aeval _),<-ms1_5,kW
    k,map_one fT,en]⟩
 let⟨g,Z,E,bX,bO,_,bU⟩:=mr (C 144*f ca (1,b)) (B K (0,1) (bk q1)) (ms1_v (0,1)) (ms1_v (1,b))
 let⟨O,L,T,bW,bN,bc,bT⟩:=mr (C 144*f S Y) (B o (0,1) (bi p1)) (ms1_v (0,1)) (ms1_v Y)
 let G0:lf:=fT 144*fX ![fW 0-fT (3/2),fW 1-fT 2] (n8 3)
 have me {d} (x y:ℂ) (h0:3≤d):ms1_e ![x,y] (ob d G0)=(if d=6 then 4*x^3*y^3-3*x^2*y^4 else 0)+
  (if d=4 then -4*x^3*y+39*x^2*y^2-25*x*y^3+3/4*y^4 else 0)+(if d=3 then -36*x^2*y+12*y^3 else 0):=
  by
  have v (t:ℂ) (F:lf):(fX ![C x*X,C y*X] F).eval t=ms1_e ![x*t,y*t] F:=by
   induction F using MvPolynomial.induction_on with
   | C c=>rw[ms1_A,algebraMap_eq,eval_C,j1]
   | add _ _ u w=>rw[ef,ms1_H,cy,u,w]
   | mul_X _ i u=>rw[eh,ms1_o,cx,u,da,j2];exact gH (_*·) (ms1_s (P:=fun i=>
     (![C x*X,C y*X] i).eval t=![x*t,y*t] i) (by rw[ms1_0,cx,eval_C,eval_X,ms1_0])
     (by change (C y*X).eval t=y*t;rw[cx,eval_C,eval_X]) i)
  have e:fX ![C x*X,C y*X] G0=C (4*x^3*y^3-3*x^2*y^4)*X^6+
   C (-4*x^3*y+39*x^2*y^2-25*x*y^3+3/4*y^4)*X^4+C (-36*x^2*y+12*y^3)*X^3+
   (C (169*x*y-327/4*y^2)*X^2+C (-144*x-3*y)*X^1+C 216):=jL fun t=>by
   rw[v];simp only[G0,n8,dH,dI,ev,ms1_o,ms1_H,ms1_9,j1,j2,op,n9,Nat.reduceAdd,ms1_0,ms1_1,
    (ms1_6 _).1,(ms1_6 _).2.1,(ms1_6 _).2.2.1,(ms1_6 _).2.2.2.1,(ms1_6 _).2.2.2.2,cy,cx,cC,
     eval_C,eval_X];ring
  have z {n} (u:n < 3):d≠n:=(gB u h0).ne'
  rw[<-od,e];simp only[cK,cI,cJ,coeff_C,mul_ite,eo,ms1_V,if_neg (z (hC 2)),
   if_neg (z (Nat.lt_succ_of_lt (hC 1))),if_neg (z (Nat.succ_pos 2)),eu]
 have U9:G0=g.aeval (ms1_v (0,1))*Z.aeval (ms1_v (1,b))+O.aeval (ms1_v (0,1))*L.aeval (ms1_v Y):=by
  dsimp only[G0];rw[hP0,N,c0,A,ms1_C,eI]
  have I (j:lg) (u v p q:ℂ):fX ![fW (0:lm)+fT p,fW 1+fT q] (j.aeval (ms1_v (u,v)))=
   (j.comp (X+C (u*p+v*q))).aeval (ms1_v (u,v)):=by
   rw[ms1_c _ j (u,v),aeval_comp,map_add,aeval_X,ms1_7,ms1_0,ms1_1,ms1_0,eI,eI,<-ms1_5,<-ms1_5,
    add_add_add_comm,<-ms1_z6]
  have bu:=bU;have bt:=bT;simp only[f,ms1_Y,ms1_7,show (-3/2:ℂ)=-(3/2) by norm_num] at bu bt
  simp only[ms1_l,<-map_neg fT,ms1_B,I,Prod.mk.eta];rw[ms1_k (fT 144),ms1_k (fT 144),bu,bt]
 have s:g.natDegree=3:=by rw[bX,r,c9,q8]
 have m:Z.natDegree=3:=by rw[bO,gl (ms1_N 144),r,c3];exact Nat.eq_sub_of_add_eq' (q8▸q6)
 let e:=R.natDegree-3;have D:1≤e:=Nat.le_sub_of_add_le hd2
 have E9:e≤3:=Nat.sub_le_of_le_add (gA (kK _ _) p6.le)
 have u:O.natDegree=3+e:=by rw[bW,r,c8];exact(hO (gA (kK 3 1) hd2)).symm
 have v:L.natDegree=3-e:=by
  rw[bN,gl (ms1_N 144),r];exact Nat.eq_sub_of_add_eq (Nat.add_left_cancel (n:=3)
   (by rw[add_left_comm,hO (gA (kK 3 1) hd2),eH,p6]))
 clear_value e;have W9:L≠0:=bc (gq (C_ne_zero.mpr (ms1_N 144)) (B _ _ p2))
 have Y9:g.coeff 3=1:=s▸E.leadingCoeff;have av:O.coeff (3+e)=1:=u▸T.leadingCoeff
 have al (d:ℕ) (x y:ℂ):ms1_e ![x,y] (ob d G0)=
  (∑k∈antidiagonal d,g.coeff k.1*y^k.1*(Z.coeff k.2*(x+b*y)^k.2))+
  (∑k∈antidiagonal d,O.coeff k.1*y^k.1*(L.coeff k.2*(Y.1*x+Y.2*y)^k.2)):=by
  rw[U9,oe,ef,oh,oh];simp only[ms1_T,en,ev]
 have ce (t:ℂ):Z.coeff 3*(1+b*t)^3+L.coeff (3-e)*t^e*(Y.1+Y.2*t)^(3-e)=4+-3*t:=by
  have d1:g.natDegree+Z.natDegree=6:=by rw[s,m]
  have d2:O.natDegree+L.natDegree=6:=by rw[u,v,add_assoc,hO E9]
  have V9:C (Z.coeff 3)*(1+C b*X)^3+C (L.coeff (3-e))*X^e*(C Y.1+C Y.2*X)^(3-e)=C 4-C 3*X:=
   gu (nM _ 1 fun n hn=>by
    have G:=(show ms1_e ![1,(n:ℂ)] (ob 6 G0)=4*1^3*(n:ℂ)^3-3*1^2*(n:ℂ)^4 by
     simpa only[Nat.reduceEqDiff,↓reduceIte,eu] using me 1 n (kK 3 3)).symm.trans
     (gH (fun F9=>ms1_e ![1,(n:ℂ)] (ob 6 F9)) U9)
    rw[oe,ms1_H,ms1_i 6 g Z (0,1) (1,b) 1 n d1.le,ms1_i 6 O L (0,1) Y 1 n d2.le,
     if_pos ⟨E.ne_zero,(fun h=>by rw[h,aC] at m;cases m),d1⟩,if_pos ⟨T.ne_zero,W9,d2⟩] at G
    simp only[leadingCoeff,s,m,u,v,Y9,av,pow_add,cz,cy,cx,cC,eval_C,eval_X,cG,one_pow,en,eo,
     ev] at G ⊢
    refine gv (gr 3 (gn (iG hn))) (by
     rw[ms1_V,mul_sub,sub_eq_zero,mul_sub,eG ((n:ℂ)^3) 4,ms1_k _ (3:ℂ),<-cg,G,eI]
     exact congrArg₂ (·+·) (by ring) (by ring)))
  have:=gH (eval t) V9;simp only[cy,cz,cx,cC,eval_C,eval_X,cG] at this;rwa[ms1_l,<-neg_mul] at this
 have H:L.coeff (3-e)≠0:=v▸gm W9;have cr:b≠0:=fun bK=>by
  have M (t:ℂ):L.coeff (3-e)*t^e*(Y.1+Y.2*t)^(3-e)=4-Z.coeff 3-3*t:=
   sub_right_comm (4:ℂ) _ _▸eq_sub_of_add_eq'
    (by have z:=ce t;rwa[bK,ms1_T,eu,one_pow,eo,neg_mul,<-ms1_l] at z)
  have h0:=M 0;rw[zero_pow (iG D),ms1_V,ms1_T,ms1_V,cs] at h0;have bI:Z.coeff 3=4:=(gS h0.symm).symm
  have a:=M 1;have l:=M (-1);have c:=M 2;rw[bI,sub_self] at a l c
  match e,D,E9,H,a,l,c with
  | 1,_,_,H,a,l,c=>
    have bv:=gs (ae (gR (gv (ms1_N 6) (by
     rw[show 6*(L.coeff 2*Y.2^2)=0-3*2-3*(0-3*1)-(0-3*-1) by rw[<-c,<-a,<-l];ring];ring))) H)
    let⟨bo,_,_,c7⟩:=ms1_p Q (1,0) V z q4 (ms1_L.mpr (af (div_eq_zero_iff.mp bK) J))
    let⟨bn,_,_,bY⟩:=ms1_p S (1,0) Y z p4 (ms1_L.mpr bv)
    exact oy 3 (iq (hC 2)) (0,1) (1,0) A9 z (mt ms1_E j8) K bo o bn (by rw[hP0,N,c7,A,bY])
  | 2,_,_,_,a,l,c=>exact ms1_N 18 ((by ring:(18:ℂ)=0-3*2-6*(0-3*1)+2*(0-3*-1)).trans
     (by rw[<-c,<-a,<-l];ring))
  | 3,_,_,_,a,_,c=>exact ms1_N 18 ((by ring:(18:ℂ)=(0-3*2)-8*(0-3*1)).trans (by rw[<-c,<-a];ring))
  | _+4,_,h3,_,_,_,_=>exact gZ (ms1_nw h3 (ms1_3 4 _))
 let⟨aL,aP⟩:=oD _ _ b Y.1 Y.2 4 (-3) e H (ms1_N 4) (neg_ne_zero.mpr (ms1_N 3)) cr D E9 ce
 have n2 {x y z:ℂ} (h:x=y*Y.1) (k:y=z):x=z*Y.1:=k▸h
 have aH:(e=2/\b=-1/4/\Y.2=-1/12*Y.1/\L.coeff 1*Y.1=-3/4)\/
  (e=1/\Y.1≠0/\b=-1/\Y.2=-2/3*Y.1/\L.coeff 2*Y.1^2=9):=aP.imp
  (fun⟨h,_,q,r0,s0⟩=>⟨h,q.trans (by ring),n2 r0 (by ring),by subst h;exact s0.trans (by ring)⟩)
  fun⟨h,n,q,r0,s0⟩=>⟨h,n,q.trans (by ring),n2 r0 (by ring),by subst h;exact s0.trans (by ring)⟩
 have aS (d:ℕ) (x:ℂ) (h3:3≤d) (h5:d≤5):=by
  have t:=(al d x 1).symm.trans (me x 1 h3);simp only[one_pow,eo,if_neg (gC h5 (hC 5)).ne,ev] at t
  let sr:=@Nat.sum_antidiagonal_eq_sum_range_succ ℂ _
  rw[sr fun i k=>g.coeff i*(Z.coeff k*(x+b)^k),sr fun i k=>O.coeff i*(L.coeff k*(Y.1*x+Y.2)^k),
   <-sum_add_distrib] at t;exact t
 exact ms1_p0 D s m u v Y9 av aL aS aH
private abbrev ms1_8 (u r : ℕ) : ℕ:=if 0 < u/\u≤r then 1 else 0
private lemma ms1_j1 {m x y k : ℕ} {U V : lj} : 1≤m->U≠(0,0)->V≠(0,0)->∀r s:ℕ,
 let W:=ms1_w U V r s;let v3:=ms1_z m
 ms1_n m U V x y k (W (1,0)) (W (0,1)) (W v3) r s+ms1_8 (W (1,0)) x+ms1_8 (W (0,1)) y+
  ms1_8 (W v3) k≤2:=by
 intro m1 hU hV r s;let⟨_,_,_,p,q1,q2⟩:=ms1_K m m1;let v3:=ms1_z m
 let I (P:Prop) [Decidable P]:=if P then 1 else 0;let c (u r:ℕ):=I (0 < u/\u≤r)
 have d:∀v n,I (n < v)+c v n=I (0 < v):=fun v n=>by
  dsimp only[I,c];by_cases a:0 < v
  · by_cases b:n < v
    · rw[if_pos b,if_pos a,if_neg fun h=>b.not_ge h.2]
    · rw[if_neg b,if_pos a,if_pos ⟨a,not_lt.mp b⟩]
  · rw[if_neg a,if_neg fun h=>a (gC (iw n) h),if_neg fun h=>a h.1]
 have e:∀w,I (0 < ms1_w U V r s w)≤I (0 < r/\ol w U)+I (0 < s/\ol w V):=fun w=>by
  dsimp only[I];by_cases h:0 < ms1_w U V r s w
  · rw[if_pos h];by_cases a:0 < r/\ol w U
    · exact if_pos a▸kK 1 _
    · by_cases b:0 < s/\ol w V
      · exact if_pos b▸ms1_3 1 _
      · have g:∀{W n},¬(0 < n/\ol w W)->(if ol w W then n else 0)=0:=fun {W _} t=>by
         by_cases u:ol w W
         · exact if_pos u▸ms1_j fun n=>t ⟨n,u⟩
         · exact if_neg u
        rw[ms1_w,g a,g b] at h;cases h
  · exact if_neg h▸iw _
 have f:∀{W},W≠(0,0)->∀n,I (0 < n/\ol (1,0) W)+I (0 < n/\ol (0,1) W)+I (0 < n/\ol v3 W)+
  I (0 < n/\¬ol (1,0) W/\¬ol (0,1) W/\¬ol v3 W)≤1:=fun {W} hW n=>by
  have g:∀{u v},¬ol u v->ol u W->¬ol v W:=fun h a b=>h (ms1_F hW a (ms1_E b))
  have z:∀{P} [Decidable P],¬P->I (0 < n/\P)=0:=fun k=>if_neg fun h=>k h.2
  have y:∀{P} [Decidable P],P->I P=1:=fun k=>if_pos k;by_cases a:0 < n
  · by_cases b:ol (1,0) W
    · rw[y ⟨a,b⟩,z (g p b),z (g q1 b),z fun h=>h.1 b]
    · rw[z b];by_cases u:ol (0,1) W
      · rw[y ⟨a,u⟩,z (g q2 u),z fun h=>h.2.1 u]
      · rw[z u];by_cases v:ol v3 W
        · rw[y ⟨a,v⟩,z fun h=>h.2.2 v]
        · rw[z v,y ⟨a,b,u,v⟩]
  · have q:∀{P} [Decidable P],I (0 < n/\P)=0:=if_neg fun h=>a h.1
    rw[q,q,q,q];exact iw 1
 intro W _;dsimp only[ms1_n];change I _+I _+I _+I _+I _+c _ _+c _ _+c _ _≤2
 rw[show ∀a b u v q A B C:ℕ,a+b+u+v+q+A+B+C=(a+A)+(b+B)+(u+C)+v+q by intros;ring,d,d,d]
 exact gA (ms1_x (ms1_x (ms1_t (ms1_t (e _) (e _)) (e _)) _) _)
  ((show ∀a A b B u U v V:ℕ,(a+A)+(b+B)+(u+U)+v+V=(a+b+u+v)+(A+B+U+V) by intros;ring)
   _ _ _ _ _ _ _ _▸ms1_t (f hU r) (f hV s))
private lemma ms1_j0 {m x y k A B p Q i T R S : ℕ} : 3≤m->x≤m-1->y≤m->k≤1->x=min p Q->
 y=min i T->k=min R S->A+ms1_8 p x+ms1_8 i y+ms1_8 R k≤2->
 B+ms1_8 Q x+ms1_8 T y+ms1_8 S k≤2->2*m-(x+y+k)+2≤A+B+((if x < m-1 then 1 else 0)+
  (if y < m then 1 else 0)+(if k < 1 then 1 else 0))->(y < m->i=y/\T=y)->
 (0 < x/\0 < y)\/(m=3/\((i=3/\3 < T)\/(T=3/\3 < i))):=by
 intro hm h1 h2 h3 f g o ha hb bd D
 let I (P:Prop) [Decidable P]:=if P then 1 else 0;let C (u r:ℕ):=I (0 < u/\u≤r)
 have J:1≤m:=gA (kK 1 2) hm;let j:=C p x+C Q x;let t:=C i y+C T y;let F (u l:ℕ):=u+I (u < l)
 have d {z} (q:0 < z):C z z=1:=if_pos ⟨q,ip z⟩
 have w (a b r) (q:0 < r) (u:r=min a b):1≤C a r+C b r:=(min_choice a b).elim
  (fun s=>by have e:=u.trans s;rw[e,d (e▸q)];exact kK 1 _)
  fun s=>by have e:=u.trans s;rw[e,d (e▸q)];exact ms1_3 1 _
 have K:A+B+j+t≤4:=gA (kK _ k) (gA (ms1_k0
  ((Nat.le_one_iff_eq_zero_or_eq_one.mp h3).elim (fun e=>by rw[e];exact iw _)
   fun e=>by rw[e];exact w R S 1 zero_lt_one (e▸o)) _)
  ((show A+C p x+C i y+C R k+(B+C Q x+C T y+C S k)=A+B+j+t+(C R k+C S k) by
    dsimp only[j,t];ring)▸ms1_t ha hb))
 have M {u l} (q:u≤l):F u l≤l:=by dsimp only[F,I];split_ifs with s;exacts[s,by rwa[eu]]
 have u:=ms1_x bd (x+y+k);rw[add_right_comm,ms1_u (gA (ms1_t (ms1_t h1 h2) h3)
  (by rw[add_right_comm,ms1_u J,two_mul])),
  show A+B+(I (x < m-1)+I (y < m)+I (k < 1))+(x+y+k)=A+B+F x (m-1)+F y m+F k 1 by
   dsimp only[F,I];ring] at u
 have N:=Nat.le_of_succ_le_succ (gA u (ms1_k0 (M h3) _))
 have Z {a b c} (G:F x (m-1)≤a) (H:F y m≤b) (E:c≤j+t):2*m+1+c≤4+a+b:=
  gA (ms1_k0 E _) (gA (ms1_x N (j+t))
   ((show A+B+F x (m-1)+F y m+(j+t)=A+B+j+t+F x (m-1)+F y m by ring)▸ms1_t (ms1_t K G) H))
 have nm {α} (h:2*m+3≤m+5):α:=gZ (ms1_nw (ms1_z2 (ms1_lr (two_mul m▸h:m+m+3≤m+2+3))) hm)
 have U {u l} (h:u < l):F u l=u+1:=gH (u+·) (if_pos h)
 have L:F 0 (m-1)=1:=U (tsub_pos_of_lt (gB (hC 1) (gA (kK 2 1) hm)))
 have O:F 0 m=1:=U (gB zero_lt_one J)
 by_cases rx:0 < x<;>by_cases ry:0 < y
 · exact gh ⟨rx,ry⟩
 · exact nm (by
    have z:=ms1_x (Z (M h1) ((ms1_j ry).symm▸O).le (gA (w p Q x rx f) (kK j t))) 1
    rwa[show 4+(m-1)+1+1=m-1+1+5 by ring,ms1_u J] at z)
 · right;have fx:F x (m-1)≤1:=((ms1_j rx).symm▸L).le;by_cases n:y < m
   · have r:t=2:=by dsimp only[t];rw[(D n).1,(D n).2,d ry]
     exact nm (eH 5 m▸Z fx ((U n).symm▸(n:y+1≤m)) (gA r.ge (ms1_3 t j)))
   · have s:=le_antisymm h2 (not_lt.mp n);have fy:F y m≤m:=by dsimp only[F,I];rw[if_neg n,eu,s]
     by_cases q:i=T
     · have r:t=2:=by have e:y=T:=g.trans (q▸min_self T);dsimp only[t];rw[q,<-e,d (e▸ry)]
       exact nm (eH 5 m▸Z fx fy (gA r.ge (ms1_3 t j)))
     · obtain rfl:m=3:=le_antisymm (ms1_z2 (show m+m≤m+3 from two_mul m▸
        ms1_lr (show 2*m+2≤m+3+2 from eH 5 m▸ Z fx fy (gA (w i T y ry g) (ms1_3 t j))))) hm
       refine⟨rfl,?_⟩;rw[s] at g;rcases min_choice i T with v|v<;>rw[v] at g
       · exact gh ⟨g.symm,ms1_4 (gA (g.trans v.symm).le (ms1_W i T)) fun l=>q (g.symm.trans l)⟩
       · exact gi ⟨g.symm,ms1_4 (gA (g.trans v.symm).le (hI i T)) fun l=>q (l.symm.trans g)⟩
 · exact gZ ((gA (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm))
    (Z ((ms1_j rx).symm▸L).le ((ms1_j ry).symm▸O).le (iw _))).not_gt (hC 6))
private lemma oJ {m : ℕ} (hm : 3 ≤ m) (f : lm → lm → lg) (α β : lm → lm → ℂ)
 (bz : ∀ a b : ℕ, b < a → 0 < b → (Nat.card (mE ![a, b] m) : ℂ) =
   Matrix.det fun i j : lm => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) :
 False:=by
 have h0:n8 m=(f 0 0).aeval (fT (α 0 0)*fW 0+fT (β 0 0)*fW 1)*
   (f 1 1).aeval (fT (α 1 1)*fW 0+fT (β 1 1)*fW 1)+
  (-f 0 1).aeval (fT (α 0 1)*fW 0+fT (β 0 1)*fW 1)*
   (f 1 0).aeval (fT (α 1 0)*fW 0+fT (β 1 0)*fW 1):=gu (nN _ 1 1 fun a b hb ha=>by
  have lt:=gB (hC b) ha;rw[ms1_9,sub_eq_zero,oa m a b lt hb,bz a b lt hb];erw[iO]
  simp only[ms1_H,ms1_o,n9,j1,j2,ms1_0,ms1_1,eval_neg,neg_mul,<-ms1_l])
 let⟨c,d,o,O,z,D,aw,_,bG⟩:=oz (f 0 0) (f 1 1) (α 0 0,β 0 0) (α 1 1,β 1 1) (gi trivial)
 let⟨e,g,Z,L,G,H,av,_,bF⟩:=oz (-f 0 1) (f 1 0) (α 0 1,β 0 1) (α 1 0,β 1 0) (gi trivial)
 have hP:=h0.trans (congrArg₂ (·+·) bG bF);have m2:2≤m:=gA (iq (hC 2)) hm;have m1:1≤m:=ms1_k5 m2
 let⟨w,J,M,N,T,bh⟩:=oC m m2 c d e g o O Z L z D aw G H av hP
 let am:ℂ:=↑(m.factorial*(m+1).factorial);have aM:am≠0:=gn (gq (go m) (go (m+1)))
 have bb:∀x y:ℂ,am*c.leadingCoeff*d.leadingCoeff*(o.1*x+o.2*y)^c.natDegree*
   (O.1*x+O.2*y)^d.natDegree+am*e.leadingCoeff*g.leadingCoeff*(Z.1*x+Z.2*y)^e.natDegree*
   (L.1*x+L.2*y)^g.natDegree=x^(m-1)*y^m*(↑(m+1)*x-(m:ℂ)*y):=fun x y=>by
  have E:=gH (fun F=>am*ms1_e ![x,y] (ob (2*m) F)) hP
  rw[oj m m1 x y,oe,ef,ms1_i (2*m) c d o O x y T.le,ms1_i (2*m) e g Z L x y bh.le,<-eF,jD aM,
   en] at E
  rw[if_pos ⟨w,J,T⟩,if_pos ⟨M,N,bh⟩,eI] at E;simp only[<-eF] at E;exact E.symm
 clear_value am;have bI:=gq (gq aM (gm w)) (gm J);have bH:=gq (gq aM (gm M)) (gm N)
 let⟨n1,n2,_,p,_,_⟩:=ms1_K m m1;let v3:=ms1_z m
 let wA:=ms1_w o O c.natDegree d.natDegree;let wB:=ms1_w Z L e.natDegree g.natDegree
 let x:=min (m-1) (min (wA (1,0)) (wB (1,0)));let y:=min m (min (wA (0,1)) (wB (0,1)))
 let k:=min 1 (min (wA v3) (wB v3))
 let⟨bU,bD,bN,_,bd⟩:=oo m m2 _ _ bI bH o O Z L z D G H _ _ _ _ T bh aw av bb
 change x=_ at bU;change y=_ at bD;change k=_ at bN;have hu (ylt:y < m):wA (0,1)=y/\wB (0,1)=y:=by
  have f0 (W:lj) (n:ℕ) (hW:W≠(0,0)):∃r:lg,r.eval 0≠0/\
   ∀t:ℂ,(W.1+W.2*t)^n=t^(if ol (0,1) W then n else 0)*r.eval t:=
   if h:ol (0,1) W then ⟨C (W.2^n),by rw[eval_C];exact gr n fun u=>hW (gY (ms1_O.mp h) u),
    fun _=>by rw[if_pos h,ms1_O.mp h,ev,eval_C,mul_pow,eG]⟩
   else ⟨(C W.1+C W.2*X)^n,by
    rw[cC,cy,cx,eval_C,eval_C,eval_X,ms1_V,eu];exact gr n (mt ms1_O.mpr h),
    fun _=>by rw[if_neg h,pow_zero,en,cC,cy,cx,eval_C,eval_C,eval_X]⟩
  let⟨r1,z1,e1⟩:=f0 o c.natDegree z;let⟨r2,z2,e2⟩:=f0 O d.natDegree D
  let⟨r3,z3,e3⟩:=f0 Z e.natDegree G;let⟨r4,z4,e4⟩:=f0 L g.natDegree H
  have aq:=gH (eval 0) (show X^(wA (0,1)-y)*(C (am*c.leadingCoeff*d.leadingCoeff)*r1*r2)+
   X^(wB (0,1)-y)*(C (am*e.leadingCoeff*g.leadingCoeff)*r3*r4)=
   X^(m-y)*(C ↑(m+1)-C (m:ℂ)*X) from gu (nM _ 1 fun n hn=>by
   have b:=bb 1 n;simp only[eo,one_pow,en,e1,e2,e3,e4] at b
   have l {q:ℂ} {P Q:lg} {U V:lj} {u v:ℕ} (hv:y≤ms1_w U V u v (0,1)):
    q*((n:ℂ)^(if ol (0,1) U then u else 0)*P.eval (n:ℂ))*
     ((n:ℂ)^(if ol (0,1) V then v else 0)*Q.eval (n:ℂ))=
    (n:ℂ)^y*((n:ℂ)^(ms1_w U V u v (0,1)-y)*(C q*P*Q).eval (n:ℂ)):=by
    simp only[cx,eval_C];rw[<-eF ((n:ℂ)^y),<-pow_add,hO hv,ms1_w,pow_add];ring
   rw[l (bD▸hI _ _),l (bD▸ms1_W _ _)] at b;rw[cz,sub_eq_zero];refine gv (gr y (gn (iG hn))) ?_
   simp only[cy,cz,cx,cC,eval_X,eval_C] at b ⊢;rw[eI,b,<-eF,<-pow_add,hO (iq ylt)]))
  simp only[cy,cx,cC,eval_X,eval_C,zero_pow (ms1_h ylt),ms1_T] at aq
  by_contra ne;rcases min_choice (wA (0,1)) (wB (0,1)) with h|h
  · have lt:y < wB (0,1):=ms1_4 (bD▸ms1_W _ _) fun u=>ne ⟨(bD.trans h).symm,u.symm⟩
    rw[<-bD.trans h,tsub_self,pow_zero,en,zero_pow (ms1_h lt),ms1_T,eu] at aq
    exact gq (gq bI z1) z2 aq
  · have lt:y < wA (0,1):=ms1_4 (bD▸hI _ _) fun u=>ne ⟨u.symm,(bD.trans h).symm⟩
    rw[<-bD.trans h,tsub_self,pow_zero,en,zero_pow (ms1_h lt),ms1_T,ev] at aq
    exact gq (gq bH z3) z4 aq
 have hv:=ms1_j0 hm (hI _ _) (hI _ _) (hI _ _) bU bD bN (ms1_j1 m1 z D _ _)
  (ms1_j1 m1 G H _ _) bd hu
 exact hv.elim (fun⟨xm,ym⟩=>
   have A {P Q:lg} {U V:lj} (hU:U≠(0,0)) (hV:V≠(0,0))
    (K:0 < ms1_w U V P.natDegree Q.natDegree (1,0))
    (B:0 < ms1_w U V P.natDegree Q.natDegree (0,1)):∃R S:lg,P.aeval (ms1_v U)*Q.aeval (ms1_v V)=
    R.aeval (ms1_v (1,0))*S.aeval (ms1_v (0,1)):=by
    by_cases r:ol (1,0) U
    · have s:ol (0,1) V:=not_not.mp fun s=>by
       rw[ms1_w,if_neg fun q=>p (ms1_F hU r (ms1_E q)),if_neg s] at B;cases B
      let⟨R,_,_,u⟩:=ms1_p P (1,0) U n1 hU r;let⟨S,_,_,v⟩:=ms1_p Q (0,1) V n2 hV s
      exact⟨R,S,u▸v▸rfl⟩
    · have q:ol (1,0) V:=not_not.mp fun s=>by rw[ms1_w,if_neg r,if_neg s] at K;cases K
      have s:ol (0,1) U:=not_not.mp fun k=>by
       rw[ms1_w,if_neg k,if_neg fun t=>p (ms1_F hV q (ms1_E t))] at B;cases B
      let⟨R,_,_,u⟩:=ms1_p P (0,1) U n2 hU s;let⟨S,_,_,v⟩:=ms1_p Q (1,0) V n1 hV q
      exact⟨S,R,by rw[u,v,eG]⟩
   let⟨t,s,h1⟩:=A z D (gB xm (gA bU.le (hI _ _))) (gB ym (gA bD.le (hI _ _)))
   let⟨r,q,h2⟩:=A G H (gB xm (gA bU.le (ms1_W _ _))) (gB ym (gA bD.le (ms1_W _ _)))
   oy m m2 (1,0) (0,1) n1 n2 p t s r q (by rw[hP,h1,h2]))
  fun⟨hm3,aB⟩=>by
   subst hm3
   have j {P Q:lg} {U V:lj} (p0:P≠0) (q0:Q≠0) (hU:U≠(0,0)) (hV:V≠(0,0)) (nv:¬ol U V)
    (hD:P.natDegree+Q.natDegree=6) (hv:0 < ms1_w U V P.natDegree Q.natDegree (0,1)):
    ∃(R S:lg) (W Y:lj),R≠0/\S≠0/\W≠(0,0)/\Y≠(0,0)/\¬ol W Y/\R.natDegree+S.natDegree=6/\ol (0,1) W/\
     R.natDegree=ms1_w U V P.natDegree Q.natDegree (0,1)/\
     P.aeval (ms1_v U)*Q.aeval (ms1_v V)=R.aeval (ms1_v W)*S.aeval (ms1_v Y):=by
    by_cases c:ol (0,1) U
    · exact⟨P,Q,U,V,p0,q0,hU,hV,nv,hD,c,(by rw[ms1_w,if_pos c,if_neg fun h=>
       nv (by rw[ol,ms1_O.mp c,ms1_O.mp h,ms1_T,ms1_V]),eu]),rfl⟩
    · have d:ol (0,1) V:=ms1_Z fun d=>by rw[ms1_w,if_neg c,if_neg d] at hv;cases hv
      exact⟨Q,P,V,U,q0,p0,hV,hU,mt ms1_E nv,eH P.natDegree Q.natDegree▸hD,d,
       by rw[ms1_w,if_neg c,if_pos d,ev],eG _ _⟩
   have p0:0 < y:=gB (Nat.succ_pos 2) (aB.elim (fun⟨u,h⟩=>bD▸le_min u.symm.le h.le)
    fun⟨u,h⟩=>bD▸le_min h.le u.symm.le)
   let⟨_,_,_,_,q1,q2,q3,q4,q5,q6,q7,q8,e1⟩:=j w J z D aw T (gB p0 (gA bD.le (hI _ _)))
   let⟨_,_,_,_,p1,p2,p3,p4,p5,p6,p7,p8,e2⟩:=j M N G H av bh (gB p0 (gA bD.le (ms1_W _ _)))
   rw[e1,e2] at hP;exact aB.elim
    (fun⟨u,h⟩=>ms1_P q1 p1 p2 q3 q4 p3 p4 q5 q6 p6 q7 (q8.trans u) p7 (p8.symm▸h) hP)
    fun⟨u,h⟩=>ms1_P p1 q1 q2 p3 p4 q3 q4 p5 p6 q6 p7 (p8.trans u) q7 (q8.symm▸h) (by rwa[eH])
private lemma ms1_gc : Continuous fun p : ℝ=>4*p^3-117*p^2+783*p-1458:=
 have c {x:ℝ}:Continuous fun _:ℝ=>x:=continuous_const
 (((c.mul (continuous_pow 3)).sub (c.mul (continuous_pow 2))).add (c.mul continuous_id)).sub c
private lemma ms1_g3 : ∃ p : ℝ,(122/23 < p/\p < 69/13)/\4*p^3-117*p^2+783*p-1458=0:=
 intermediate_value_Ioo' (by norm_num) ms1_gc.continuousOn ⟨by norm_num,by norm_num⟩
private lemma oK :
 Irreducible (C (4:ℚ)*X^3-C 117*X^2 +C 783*X-C 1458) /\
 (∀p:ℝ,p≤9/4->4*p^3-117*p^2+783*p-1458 ≤ -243) /\(∃O a3 Z:ℝ,
  (33/10 < O/\O<34/10)/\(5 < a3/\a3<6)/\(20 < Z/\Z<21) /\
  (∀p∈({O,a3,Z} : Finset ℝ),4*p^3-117*p^2+783*p-1458=0)):=by
 refine⟨?_,fun p hp=>?_,?_⟩
 · let P:Polynomial ℚ:=C 4*X^3-C 117*X^2+C 783*X-C 1458
   have d:P.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
     simp only[P,cL,cK,cI,cJ,coeff_X,coeff_C,if_neg hn.ne',if_neg (g9 hn).ne',
      if_neg (g9 (g9 hn)).ne,if_neg (iG (g9 (g9 (g9 hn)))),ms1_V,eu,cs])
    (by simp only[P,cL,cK,cI,cJ,coeff_X,coeff_C,Nat.reduceEqDiff,↓reduceIte,ms1_V,eu,cs,eo]
        exact OfNat.ofNat_ne_zero 4)
   have L (q:ℚ):P.eval q≠0:=fun c=>by
    let r:=q/3;have y:4*r^3-39*r^2+87*r-54=0:=by
     have e:4*q^3-117*q^2+783*q-1458=0:=by simpa only[P,cz,cy,cx,cC,eval_C,eval_X] using c
     rw[show 4*r^3-39*r^2+87*r-54=(4*q^3-117*q^2+783*q-1458)/27 by dsimp only[r];ring,e];norm_num
    clear_value r;let a:ℤ:=r.num;let b:ℤ:=r.den;let f (x v:ℤ):=4*x^3-39*x^2*v+87*x*v^2-54*v^3
    have D:f a b=0:=Int.cast_injective (α:=ℚ) (by
     have u:(a:ℚ)=r*b:=by dsimp only[a,b];rw[d5,<-jC (r.num:ℚ) (gn r.pos.ne'),Rat.num_div_den]
     simp only[f,Int.cast_sub,Int.cast_add,bP,Int.cast_pow,Int.cast_ofNat,Int.cast_zero,u]
     trans (b:ℚ)^3*(4*r^3-39*r^2+87*r-54)
     · ring
     rw[y,ms1_V])
    let m (x:ℤ):Fin 5:=⟨(x%5).toNat,(Int.toNat_lt (Int.emod_nonneg x (by rintro⟨⟩))).mpr
     (Int.emod_lt_of_pos x (by norm_num))⟩
    have o (x:ℤ):x%5=(m x).1:=(gP (Int.emod_nonneg x (by rintro⟨⟩))).symm
    have g (x:ℤ):Int.ModEq 5 x (m x).1:=o x▸(Int.emod_emod x 5).symm
    have p {x v} (u:Int.ModEq 5 a x) (w:Int.ModEq 5 b v):Int.ModEq 5 (f x v) 0:=
     (((((u.pow 3).mul_left 4).sub (((u.pow 2).mul_left 39).mul w)).add
      ((u.mul_left 87).mul (w.pow 2))).sub ((w.pow 3).mul_left 54)).symm.trans (D▸.rfl)
    have s:∀u:Fin 5,u.1=0\/Int.ModEq 5 ((u.1:ℤ)^4) 1
     | ⟨0,_⟩=>gh rfl | ⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩=>gi (by rw[Int.ModEq];norm_num)
    have B:b%5=0:=(s (m b)).elim (fun z=>by rw[o b,z];rfl) fun z=>gZ (by
     have k:=((g b).pow 4).trans z;have j:=(p (eo a▸k.mul_left a).symm .rfl).mul_right b
     rw[show f (a*b^4) b*b=f (a*b^3) 1*b^4 by dsimp only[f];ring] at j
     have u:=g (a*b^3);have i:Int.ModEq 5 (f (m (a*b^3)).1 1) 0:=(((((u.pow 3).mul_left 4).sub
      (((u.pow 2).mul_left 39).mul_right 1)).add ((u.mul_left 87).mul_right (1^2))).sub
      .rfl).symm.trans ((eo (f (a*b^3) 1)▸(Int.ModEq.refl _).mul k).symm.trans (ms1_T b▸j))
     have r:∀u:Fin 5,¬Int.ModEq 5 (f u.1 1) 0
      | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩=>by dsimp only[f,Int.ModEq];norm_num
     exact r _ i)
    have A:a%5=0:=by
     have r:∀u:Fin 5,Int.ModEq 5 (f u.1 0) 0->(u.1:ℤ)=0
      | ⟨0,_⟩=>fun _=>rfl | ⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩=>by dsimp only[f,Int.ModEq];norm_num
     rw[o a];exact r _ (p (g a) (by rw[Int.ModEq,B];rfl))
    exact(show ¬5∣1 by rintro⟨_|_|k,h⟩<;>cases h) (r.reduced▸Nat.dvd_gcd
     (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero A))
     (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero B)))
   have t {Q:Polynomial ℚ} (E:Q≠0) (H:∀q,Q.eval q≠0) (S:Q.natDegree≤1):IsUnit Q:=by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp S with h|h
    · exact isUnit_iff.mpr ⟨Q.coeff 0,iy fun z=>E ((h9 h).trans (z▸map_zero C)),(h9 h).symm⟩
    · refine gZ (H (-Q.coeff 0/Q.coeff 1) ?_);conv_lhs=>arg 2;rw[eq_X_add_C_of_natDegree_le_one S]
      simp only[cy,cx,eval_C,eval_X];rw[neg_div,mul_neg,j0 _ (h▸gm E),neg_add_cancel]
   have l:P≠0:=fun h=>nomatch aC (R:=ℚ)▸h▸d;change Irreducible P;clear_value P
   refine irreducible_iff.mpr ⟨fun u=>(nomatch d.symm.trans (natDegree_eq_zero_of_isUnit u)),
    fun A B e=>?_⟩
   have w:A≠0:=fun h=>l (e.trans (h▸ms1_T B));have v:B≠0:=fun h=>l (e.trans (h▸ms1_V A))
   have K:A.natDegree+B.natDegree=3:=by rw[<-ib w v,<-e,d]
   exact(or_iff_not_imp_left.mpr fun h=>ms1_z2 (gA (ms1_x (not_le.mp h) _) K.le)).imp
    (t w fun q c=>L q (by rw[e,cx,c,ms1_T])) (t v fun q c=>L q (by rw[e,cx,c,ms1_V]))
 · have q:4*p-9≤0:=by linarith
   linarith[show (4*p-9)*((4*p-9)^2-90*(4*p-9)+1269)=16*(4*p^3-117*p^2+783*p-1215) by ring,
    mul_nonpos_of_nonpos_of_nonneg q (by linarith[sq_nonneg (4*p-9)]:0≤(4*p-9)^2-90*(4*p-9)+1269)]
 · have T (a b:ℝ) (u:a≤b) (h:4*a^3-117*a^2+783*a-1458 < 0/\0 < 4*b^3-117*b^2+783*b-1458):=
    intermediate_value_Ioo u ms1_gc.continuousOn h
   let⟨O,F,M⟩:=T (33/10) (34/10) (by norm_num) ⟨by norm_num,by norm_num⟩
   let⟨G,⟨_,_⟩,N⟩:=ms1_g3;let⟨Z,J,R⟩:=T 20 21 (by norm_num) ⟨by norm_num,by norm_num⟩
   exact⟨O,G,Z,F,⟨by linarith,by linarith⟩,J,fun p h=>(fg.mp h).elim (fun e=>e▸M) fun h=>
    (fg.mp h).elim (fun e=>e▸N) fun h=>fh.mp h▸R⟩
private lemma oL (p d k : ℂ) (hp : p ≠ 0) (hd : d ≠ 0) (aw : d ^ 2 = 9 - 4 * p) :
 let α:=(-3+d)/2;let o:=(-3-d)/2;let m0:=(25/4:ℂ)+(1/2:ℂ)*k^2*p*(9-2*p);let u1:=o^2*k
 let r1:=α^2*k;let v1:=o*d*k;let s1:= -α*d*k;let u0:=(3/4*o+m0*o^2)/p;let r0:=(3/4*α+m0*α^2)/p
 let w1:=6*d-(u0-r0)-(u1*v1-r1*s1);let w2:=-d*(o*u0+α*r0);let v0:=(-α^2*w1+w2)/(3*d)
 let s0:=(w2-o^2*w1)/(3*d)
 (α*u0*v1-o*r0*s1-6*d =(d/2)*(k*(9-2*p)-1)*(p*k^2*(9-2*p)+p*k+12)) /\
 (4*p^2*(u0*v0-r0*s0+(3/2:ℂ)*d) =9*d*(3-p)*(p*k^2*(9-2*p)+p*k+12) *(p*k^2*(9-2*p)-p*k+12)) /\
 (k*(9-2*p)=1->4*p^3-117*p^2+783*p-1458=0 ->∀x y:ℂ,(-1/d) *
    ((y^2+u1*y+u0)*((α*x+y)^2+v1*(α*x+y)+v0) - (y^2+r1*y+r0)*((o*x+y)^2+s1*(o*x+y)+s0)) =
   3*x^2*y^2-2*x*y^3-(3/4:ℂ)*x^2 +(25/2:ℂ)*x*y-6*y^2-6*x+(27/2:ℂ)):=by
 intro a o m _ _ _ _ b c U W r s;have H:3*d≠0:=gq (ms1_N 3) hd
 have e:p*b=3/4*o+m*o^2:=j0 _ hp;have f:p*c=3/4*a+m*a^2:=j0 _ hp
 have n:3*d*r=-a^2*U+W:=j0 _ H;have t:3*d*s=W-o^2*U:=j0 _ H
 let q:=9-2*p;have M:m=25/4+1/2*k^2*p*q:=rfl;have v:W=-d*(o*b+a*c):=rfl
 have u:U=6*d-(b-c)-(o^2*k*(o*d*k)-a^2*k*(-a*d*k)):=rfl
 have A:a=(-3+d)/2:=rfl;have O:o=(-3-d)/2:=rfl;let w:=aw;clear_value a o m b c U W r s
 have g:a*o=p:=gv (ms1_N 4) (by rw[A,O,show 4*((-3+d)/2*((-3-d)/2))=9-d^2 by ring,w];ring)
 have j:o^2-a^2=3*d:=by rw[O,A];ring
 have l:o+a=-3:=by rw[O,A];ring
 have E:o-a=-d:=by rw[O,A];ring
 have h:o^2+a^2=q:=by rw[show o^2+a^2=(o+a)^2-2*(a*o) by ring,l,g];dsimp only[q];ring
 have J:o^3+a^3=9*p-27:=by rw[show o^3+a^3=(o+a)*(o^2+a^2-a*o) by ring,l,h,g];dsimp only[q];ring
 have L:p*(b+c)=-9/4+m*q:=by rw[eI,e,f,<-h,show (-9/4:ℂ)=3/4*(o+a) by rw[l];ring];ring
 have P:p*(b-c)=d*(3*m-3/4):=by rw[mul_sub,e,f,A,O];ring
 have T:p*(o*b+a*c)=3/4*q+9*m*(p-3):=by
  rw[eI,ms1_k p o,ms1_k p a,e,f,show 9*m*(p-3)=m*(9*p-27) by ring,<-J,<-h];ring
 have G:a^2*b-o^2*c=3/4*d:=gv hp (by
  rw[mul_sub,ms1_k p,ms1_k p,e,f,show 3/4*d=-3/4*(o-a) by rw[E];ring,<-g];ring)
 have Q:a*b*(o*d*k)-o*c*(-a*d*k)-6*d=(d/2)*(k*q-1)*(p*k^2*q+p*k+12):=by
  rw[show a*b*(o*d*k)-o*c*(-a*d*k)=a*o*(b+c)*d*k by ring,g,L,M];dsimp only[q];ring
 have i:p*U=d*(6*p+3/4-3*m-p*k^2*(9*p-27)):=by rw[u,mul_sub,mul_sub,P,<-J];ring
 have Y:3*(b*r-c*s)=-3/4*U-(b-c)*(o*b+a*c):=gv hd (by
  rw[show d*(3*(b*r-c*s))=b*(3*d*r)-c*(3*d*s) by ring,n,t,
   show b*(-a^2*U+W)-c*(W-o^2*U)=-(a^2*b-o^2*c)*U+(b-c)*W by ring,G,v];ring)
 have R:4*p^2*(b*r-c*s+3/2*d)=9*d*(3-p)*(p*k^2*q+p*k+12)*(p*k^2*q-p*k+12):=gv (ms1_N 3) (by
  rw[show 3*(4*p^2*(b*r-c*s+3/2*d))=4*p^2*(3*(b*r-c*s))+18*p^2*d by ring,Y,
   show 4*p^2*(-3/4*U-(b-c)*(o*b+a*c))=-3*p*(p*U)-4*(p*(b-c))*(p*(o*b+a*c)) by ring,i,P,T,M]
  dsimp only[q];ring)
 refine⟨Q,R,fun N Z x y=>?_⟩
 have D:a*b*(o*d*k)-o*c*(-a*d*k)=6*d:=gS (by rw[Q,N,sub_self,ms1_V,ms1_T])
 have K:p*k^2*q=p*k:=by rw[sq,eF p,eF k,N,eo]
 have I:b*r-c*s=-(27/2*d):=ms1_z1 (ae (gR (show 4*p^2*q*(b*r-c*s+27/2*d)=0 by
  rw[show 4*p^2*q*(b*r-c*s+27/2*d)=q*(4*p^2*(b*r-c*s+3/2*d))+48*p^2*q*d by ring,R,K,sub_self,ev,
   show q*(9*d*(3-p)*(p*k+p*k+12)*12)=216*d*(3-p)*(p*(k*q)+6*q) by ring,N,<-ms1_V (-24*d),<-Z]
  dsimp only[q];ring))
  (gq (gq (ms1_N 4) (gr 2 hp)) fun z=>ms1_2.symm (by dsimp only[q] at z;rwa[z,ms1_V] at N)))
 have B:a*b-o*c=-m*d:=gv hp (by
  rw[mul_sub,ms1_k p,ms1_k p,e,f,show -m*d=m*(o-a) by rw[E];ring,<-g];ring)
 have S:r-s=U:=gv H (by rw[mul_sub,n,t,<-j];ring)
 have V:o^2*r-a^2*s=W:=gv H (by rw[mul_sub,ms1_k (3*d),ms1_k (3*d),n,t,<-j];ring);refine gv hd (by
  rw[<-eF,j0 _ hd,cm,eq_comm,<-neg_eq_iff_eq_neg];symm
  trans x*(a*b*(o*d*k)-o*c*(-a*d*k))+(b*r-c*s)+x^2*(a^2*b-o^2*c)+
   x*y*(2*(a*b-o*c)+d*k^2*(a*o)*(o^2+a^2))+y^2*(r-s+(b-c)+(o^2*k*(o*d*k)-a^2*k*(-a*d*k)))+
   y*k*(o^2*r-a^2*s-W)-(o^2-a^2)*x^2*y^2-2*(o-a)*x*y^3+2*k*(a*o)*(o-a+d)*x*y^2+
   k*(d*(o+a)+(o^2-a^2))*y^3
  · rw[v];ring
  rw[D,I,G,B,g,h,M,S,u,V,j,l,E];ring)
private lemma ms1_y {b1 b0 : ℂ} (hd : b1 ^ 2 - 4 * b0 ≠ 0) :
 ∃ c l m : ℂ,∀ z : ℂ,z^2+b1*z+b0=c*(lM ℂ 2).eval (l*z+m):=
 let⟨O,o⟩:=IsAlgClosed.exists_eq_mul_self (b1^2-4*b0);have L:O≠0:=fun h=>hd (by rw[o,h,ms1_T])
 ⟨2*O^2,O⁻¹,(b1*O⁻¹+1)/2,fun z=>gv (ms1_N 4) (by
  rw[lM,show (2:ℕ).factorial=2 from rfl,dK,dK,dL,en,dW,dV,dX,cx,eval_C,cx,cz,cz,eval_X,eval_C,
   eval_C]
  let u:=O⁻¹*z+(b1*O⁻¹+1)/2;have g:2*O*u=2*z+b1+O:=by
   rw[show 2*O*u=O*O⁻¹*(2*z+b1)+O by dsimp only[u];ring,jD L,en]
  trans (2*z+b1)^2-(b1^2-4*b0)
  · ring
  rw[o];symm;trans 2*O*u*(2*O*u-2*O)
  · ring
  rw[g];ring)⟩
private lemma ms1_M {F : Type} [Field F] [CharZero F] {e k m d a o u r v P Q R S : F} :
 e≠0->d≠0->(9-2*e)*k=1->d^2=9-4*e->a=(-3+d)/2->o=(-3-d)/2->e*u=3/4*o+m*o^2->e*r=3/4*a+m*a^2->
 3*d*v=-a^2*(6*d-(u-r)-(o^2*k*(o*d*k)-a^2*k*(-a*d*k)))+-d*(o*u+a*r)->e*P=-9/8+m*(9-2*e)/2->
 e*Q=-3/8+3/2*m->R=6-2*Q+9*k^2*(3-e)->3*S=3*P+(9-4*e)*Q-(9-2*e)*R/2->
 ((o^2*k)^2-4*u=1/4+9/4*k^2*(9-4*e)-4*P+(3/2*k-4*Q)*d)/\
 ((o*d*k)^2-4*v=((9-4*e)^2+9*(9-4*e))*k^2/4-4*S+(3/2*(9-4*e)*k^2-2*R)*d):=by
 intro H D K E A O U V W p q x y;have f:e=(9-d^2)/4:=by rw[E];ring
 have L:(9+d^2)*k=2:=by rw[show 9+d^2=2*(9-2*e) by rw[E];ring,eF,K,eo]
 have c:o^2*k=1/2+3/2*k*d:=by rw[O,show ((-3-d)/2)^2*k=(9+d^2)*k/4+3/2*k*d by ring,L];ring
 have g:a^2*k=1/2-3/2*k*d:=by rw[A,show ((-3+d)/2)^2*k=(9+d^2)*k/4-3/2*k*d by ring,L];ring
 have l:u=P+Q*d:=gv H (by rw[eI,<-eF,p,q,U,O,f];ring)
 have n:r=P-Q*d:=gv H (by rw[mul_sub,<-eF,p,q,V,A,f];ring)
 have z:v=S+R/2*d:=gv (gq (ms1_q 3) D) (gS (by
  rw[show 3*d*(S+R/2*d)=d*(3*S)+3/2*R*d^2 by ring,W,y,c,g,l,n,A,O,x,<-E,f]
  trans 3/16*d*(-3+d)^2*k*((9+d^2)*k-2)
  · ring
  rw[L];ring))
 exact⟨by rw[c,l,<-E];ring,by rw[O,z,<-E];ring⟩
private lemma oQ :
 ∃(c α β γ:lm->lm->ℂ) (k:lm->lm->ℕ),∀a b:ℕ,b < a->0 < b ->(Nat.card (mE ![a,b] 2):ℂ) =
    Matrix.det fun i j:lm =>c i j*(lM ℂ (k i j)).eval
      (α i j*(a:ℂ)+β i j*(b:ℂ)+γ i j):=by
 let⟨p,⟨l,n⟩,w⟩:=ms1_g3;let q:=9-2*p;let D:=9-4*p;let f:=q⁻¹;have E:p≠0:=by linarith
 have G:q*f=1:=jD (by linarith);have L:0 < 4*p-9:=by linarith
 let s:=Real.sqrt (4*p-9)
 have N:s≠0:=(Real.sqrt_pos.mpr L).ne';have A:s^2=4*p-9:=Real.sq_sqrt L.le
 let M:=25/4+1/2*f^2*p*q;let X:=(-9/8+M*q/2)/p;let Y:=(-3/8+3/2*M)/p
 let Z:=6-2*Y+9*f^2*(3-p);let K:=(3*X+D*Y-q*Z/2)/3;have Q:p*Y=-3/8+3/2*M:=j0 _ E
 have R:3/2*f-4*Y≠0:=fun z=>by
  have c:141*p-648=2*p*q*(3/2*f-4*Y)+8*q*(p*Y-(-3/8+3/2*M))+3*p*(2*q*f+1)*(q*f-1):=by ring
  rw[z,Q,G] at c;linarith
 have S:3/2*D*f^2-2*Z≠0:=fun z=>by
  have c:3*(-548*p^2+4743*p-9720)=2*p*q^2*(3/2*D*f^2-2*Z)-8*q^2*(p*Y-(-3/8+3/2*M))-
   3*p*(4*p-9)*(q*f+1)*(q*f-1)+24*(4*p^3-117*p^2+783*p-1458):=by ring
  rw[z,Q,G,w] at c;have:=sq_lt_sq' (by linarith) n;linarith
 let e:ℂ:=p;let k:ℂ:=f;let m:ℂ:=25/4+1/2*k^2*e*(9-2*e);let J:=Complex.I;let jI:=Complex.I_ne_zero
 have rn {x:ℝ} (h:x≠0):(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h;have P:e≠0:=rn E
 have T:(D:ℂ)=9-4*e:=by dsimp only[D,e];norm_cast
 have U:(q:ℂ)=9-2*e:=by dsimp only[q,e];norm_cast
 let cA:=Complex.ofReal_add;let cS:=Complex.ofReal_sub;let cM:=Complex.ofReal_mul
 let cD:=Complex.ofReal_div;let cP:=Complex.ofReal_pow;let c1:=Complex.ofReal_one
 let cN:=Complex.ofReal_neg;let cR:=Complex.ofReal_ofNat
 have V:(9-2*e)*k=1:=by rw[<-U,<-cM,G,c1]
 have W:(M:ℂ)=m:=by rw[show m=25/4+1/2*k^2*e*q by rw[U]];simp only[M,e,k,cA,cM,cD,cP,c1,cR]
 have x3:e*X=-9/8+m*(9-2*e)/2:=by rw[<-W,<-U,<-cM,(j0 _ E:p*X=-9/8+M*q/2)];norm_cast
 have x4:e*Y=-3/8+3/2*m:=by rw[<-W,<-cM,Q];simp only[cA,cM,cD,cN,cR]
 have x1:(Z:ℂ)=6-2*Y+9*k^2*(3-e):=by dsimp only[Z,e,k];norm_cast
 have x2:3*(K:ℂ)=3*X+(9-4*e)*Y-(9-2*e)*Z/2:=by
  rw[<-T,<-U];exact_mod_cast (j0 _ (ms1_q 3):3*K=_)
 have hE:4*e^3-117*e^2+783*e-1458=0:=by dsimp only[e];exact_mod_cast w
 have dq {t:ℝ} (h:t^2=4*p-9):((t:ℂ)*J)^2=9-4*e:=by
  rw[mul_pow,Complex.I_sq,mul_neg_one,<-cP,h,<-neg_sub (9:ℝ),cN,T,neg_neg]
 have ek:(f:ℂ)=k:=rfl;clear_value q D f s M X Y Z K e k
 have dc (t:ℝ) (ht:t≠0) (hA:t^2=4*p-9) (d a o u r v:ℂ) (ed:d=t*J) (ha:a=(-3+d)/2)
  (ho:o=(-3-d)/2) (hu:e*u=3/4*o+m*o^2) (hr:e*r=3/4*a+m*a^2)
  (hv:3*d*v=-a^2*(6*d-(u-r)-(o^2*k*(o*d*k)-a^2*k*(-a*d*k)))+-d*(o*u+a*r)):
  (o^2*k)^2-4*u≠0/\(o*d*k)^2-4*v≠0:=by
  let⟨w1,w2⟩:=ms1_M P (ed▸gq (rn ht) jI) V (ed▸dq hA) ha ho hu hr hv
   x3 x4 x1 x2
  have i0 {x y:ℝ} (z:(x:ℂ)+(y:ℂ)*d=0):y=0:=af (gR (by
   have h:=gH Complex.im z;rwa[ed,Complex.add_im,<-eF,<-cM,Complex.mul_im,
    q4,q4,q5,q6,q7,eo,ms1_V,eu,ev,Complex.zero_im] at h)) ht
  exact⟨fun z=>R (i0 (x:=1/4+9/4*f^2*D-4*X) (by
    simp only[cA,cS,cM,cD,cP,c1,cR,ek,T];exact w1.symm.trans z)),
   fun z=>S (i0 (x:=(D^2+9*D)*f^2/4-4*K) (by
    simp only[cA,cS,cM,cD,cP,cR,ek,T];exact w2.symm.trans z))⟩
 let d:ℂ:=s*J;let g:=(-3+d)/2;let O:=(-3-d)/2;have hd:d≠0:=gq (rn N) jI
 have H:3*d≠0:=gq (ms1_N 3) hd;let u0:=(3/4*O+m*O^2)/e;let r0:=(3/4*g+m*g^2)/e
 let w1:=6*d-(u0-r0)-(O^2*k*(O*d*k)-g^2*k*(-g*d*k));let w2:=-d*(O*u0+g*r0)
 let v0:=(-g^2*w1+w2)/(3*d);let s0:=(w2-O^2*w1)/(3*d)
 have i1:e*u0=3/4*O+m*O^2:=j0 _ P;have i2:e*r0=3/4*g+m*g^2:=j0 _ P
 have i3:3*d*v0=-g^2*w1+w2:=j0 _ H;have i4:3*d*s0=w2-O^2*w1:=j0 _ H
 have ed:d=s*J:=rfl;have eg:g=(-3+d)/2:=rfl;have eO:O=(-3-d)/2:=rfl
 have B:∀x y:ℂ,-1/d*((y^2+O^2*k*y+u0)*((g*x+y)^2+O*d*k*(g*x+y)+v0)-
  (y^2+g^2*k*y+r0)*((O*x+y)^2+-g*d*k*(O*x+y)+s0))=
  3*x^2*y^2-2*x*y^3-3/4*x^2+25/2*x*y-6*y^2-6*x+27/2:=
  (oL e d k P hd (dq A)).2.2 ((eG k _).trans V) hE
 clear_value m d g O u0 r0 v0 s0
 let⟨du,dv⟩:=dc s N A d g O u0 r0 v0 ed eg eO i1 i2 i3
 let⟨dr,ds⟩:=dc (-s) (neg_ne_zero.mpr N) ((neg_sq s).trans A) (-d) O g r0 u0 s0
  (by rw[ed,Complex.ofReal_neg,neg_mul]) eO (by rw[eg,sub_neg_eq_add]) i2 i1
  (by rw[show 3*-d*s0=-(3*d*s0) by ring,i4];ring)
 rw[show g*-d*k=-g*d*k by rw[mul_neg,<-neg_mul]] at ds
 let⟨b1,n1,p1,t1⟩:=ms1_y du;let⟨b2,n2,p2,t2⟩:=ms1_y dv
 let⟨b3,n3,p3,t3⟩:=ms1_y dr;let⟨b4,n4,p4,t4⟩:=ms1_y ds;let C:ℂ:=-1/12*d⁻¹
 refine⟨ms1_m (C*b1) b3 (C*b4) b2,ms1_m 0 0 (n4*O) (n2*g),ms1_m n1 n3 n4 n2,
  ms1_m (n1*(3/2)+p1) (n3*(3/2)+p3) (n4*(O+3/2)+p4) (n2*(g+3/2)+p2),fun _ _=>2,fun a b aj hb=>?_⟩
 have o:ms1_e ![(a:ℂ)+1,(b:ℂ)+3/2] ot=12*ms1_e ![(a:ℂ),b] (n8 2):=by
  rw[ot,ms1_o,j1,op];exact gH (12*·) (gH (fun q=>ms1_e q (n8 2)) (funext (ms1_s
   (by rw[ms1_0,ms1_0,ms1_9,j2,j1,ms1_0,add_sub_cancel_right])
   (by change ms1_e _ (fW 1-fT (3/2))=b;rw[ms1_9,j2,j1];exact add_sub_cancel_right _ _))))
 rw[ou] at o;simp only[ms1_H,ms1_9,ms1_o,map_pow,j1,j2,ms1_0,ms1_1] at o
 have f1 {x y:ℂ}:0*(a:ℂ)+x*b+(x*(3/2)+y)=x*(b+3/2)+y:=by ring
 have f2 {x z y:ℂ}:x*z*(a:ℂ)+x*b+(x*(z+3/2)+y)=x*(z*(a+1)+(b+3/2))+y:=by ring
 rw[<-oa 2 a b aj hb];erw[iO];dsimp only[ms1_m,Fin.val_zero,Fin.val_one]
 rw[f1,f1,f2,f2,eF C b1,eF C b4,<-t1,<-t3,<-t2,<-t4,eF C,ms1_k _ C,<-mul_sub]
 exact gv (ms1_N 12) (by rw[<-eF (12:ℂ),show 12*C=-1/d by dsimp only[C];ring,(B _ _).trans o])
private abbrev ms2_U:lg->ℕ:=natDegree
private abbrev ms2_O:lg->ℂ:=leadingCoeff
private abbrev ms2_X:=@Nat.add_left_cancel
private abbrev ms2_a1:=@mul_le_mul_of_nonneg_left
private abbrev ms2_a2:=@Nat.mul_lt_mul_of_pos_left
private lemma ms2_a3 (x y : ℂ) : x - y=x+ -y:=sub_eq_add_neg x y
private abbrev ms2_a4:=@Nat.le_succ_of_le
private abbrev ms2_a5:=Nat.zero_lt_two
private abbrev ms2_y:=@MvPolynomial.eval
private abbrev ms2_o:=@cons_val_zero
private abbrev ms2_k:=@cons_val_one
private lemma ms2_e {x y : ℂ} : x - y=0↔x=y:=sub_eq_zero
private abbrev ms2_r (w : lj):=w.1.im=0/\w.2.im=0
private abbrev ms2_s (x y : ℂ):=x+y= -3/\4*(x*y)^3-117*(x*y)^2+783*(x*y)-1458=0
private lemma ms2_f (P Q : lg) (x : ℂ) : (P.comp Q).eval x=P.eval (Q.eval x):=eval_comp
private lemma ms2_a (x : ℂ) : 0*x=0:=zero_mul x
private lemma ms2_b (x : ℂ) : x*0=0:=mul_zero x
private lemma ms2_5 (x : ℂ) : x^0=1:=pow_zero x
private lemma ms2_9 (x : ℂ) : x^1=x:=pow_one x
private lemma ms2_R (x y : ℂ) : -x*y=-(x*y):=neg_mul x y
private lemma ms2_4 (n : ℕ) : (1 : ℂ)^n=1:=one_pow n
private lemma ms2_1 (a x : ℂ) : (C a).eval x=a:=eval_C
private lemma ms2_2 : (2 : ℂ)≠0:=two_ne_zero
private lemma ms2_3 (x : ℂ) : (X : lg).eval x=x:=eval_X
private lemma ms2_8 {a b : ℂ} (e : a * b = 0) (h : a ≠ 0) : b=0:=ae (gR e) h
private lemma ms2_N {a b : ℂ} (e : a * b = 0) (h : b ≠ 0) : a=0:=af (gR e) h
private lemma ms2_W (t s e g : ℂ) : (t*s)^2+e*t*(t*s)+g*t^2=t^2*(s^2+e*s+g):=by ring
private lemma ms2_6 (g : lm -> ℂ) (p q : lf) : ms2_y g (p-q)=ms2_y g p - ms2_y g q:=map_sub _ p q
private lemma ms2_7 (P Q R S : lg) (a b c d e f g h x y : ℂ) : ms2_y ![x,y]
 (P.aeval (fT a*fW 0+fT b*fW 1)*Q.aeval (fT c*fW 0+fT d*fW 1)+
  R.aeval (fT e*fW 0+fT f*fW 1)*S.aeval (fT g*fW 0+fT h*fW 1))=
 P.eval (a*x+b*y)*Q.eval (c*x+d*y)+R.eval (e*x+f*y)*S.eval (g*x+h*y):=by
 have k (A:lg) u v:ms2_y ![x,y] (A.aeval (fT u*fW 0+fT v*fW 1))=A.eval (u*x+v*y):=by
  rw[n9,ef,eh,eh,j1,j1,j2,j2,ms2_o,ms2_k,ms2_o]
 rw[ef,eh,eh,k,k,k,k]
private def ms2_q (x y : ℂ) : ℂ:=3*x^2*y^2-2*x*y^3-3/4*x^2+25/2*x*y-6*y^2-6*x+27/2
private def ms2_g (P Q : lg) (u v : lj) (k : ℕ) (x y : ℂ) : ℂ:=∑i∈range (k+1),P.coeff i*Q.coeff
 (k-i)*(u.1*x+u.2*y)^i*(v.1*x+v.2*y)^(k-i)
private def ms2_h (d e : ℂ) (P Q R S : lg) (u v U V : lj) (k : ℕ) (x y : ℂ) : ℂ:=d*ms2_g P Q u v k
 x y+e*ms2_g R S U V k x y
private def ms2_Q (d e : ℂ) (P Q R S : lg) (O a0 o Z : lj):=∀x y,d*(O.1*x+O.2*y)^(ms2_U
 P)*(a0.1*x+a0.2*y)^ms2_U Q+ e*(o.1*x+o.2*y)^ms2_U R*(Z.1*x+Z.2*y)^ms2_U S=x*y^2*(3*x-2*y)
private abbrev ms2_J (d e : ℂ) (P Q R S : lg) (O A o Z : lj):=ms2_h d e P Q R S O A o Z 0 0
 0=27/2/\(∀x y,ms2_h d e P Q R S O A o Z 1 x y= -6*x)/\(∀x y,ms2_h d e P Q R S O A o Z 2 x y=
 -3/4*x^2+25/2*x*y-6*y^2)/\(∀x y,ms2_h d e P Q R S O A o Z 3 x y=0)/\
 ms2_Q (d*ms2_O P*ms2_O Q) (e*ms2_O R*ms2_O S) P Q R S O A o Z
private def ms2_m (P Q R S : lg):=(ms2_U P)+ms2_U Q=4/\ms2_U R+ms2_U S=4/\ms2_O P=1/\ms2_O Q=1/\
  ms2_O R=1/\ms2_O S=1
private def ms2_v (w : lj) (P Q : lg) (U V : lj) : ℕ:=(if ol w U then ms2_U P else 0)+(if ol w V
 then ms2_U Q else 0)
private abbrev ms2_mv (w : lj) (P Q R S : lg) (O A o Z : lj) : ℕ:=min (ms2_v w P Q O A) (ms2_v w R
 S o Z)
private def ms2_B (r s : ℚ) (B : ℕ) (F : ℕ -> ℕ -> ℂ):=∃(f:lg) (α β:ℝ),∀a b:ℕ,B≤b->r*b < a->a <
 s*b->F a b=f.eval ((α:ℂ)*(2*a:ℕ)+β*(2*b:ℕ))
private def ms2_S (r s : ℚ) (B : ℕ) (F : ℕ -> ℕ -> ℂ):=∃(c:ℂ) (p q u v w z:ℤ),c≠0/\∀a b:ℕ,B≤b->r*b
 < a->a<s*b->1≤v*a+w*b/\1≤(p-v)*a+(q-w)*b/\ 0≤v*a+w*b+z/\v*a+w*b+z≤p*a+q*b+u/\F a
  b=c*((p*a+q*b+u).toNat.choose (v*a+w*b+z).toNat:ℕ)
private def ms2_E (T : ℕ) (N D : lg) (f : ℕ -> ℂ):=∀t,T≤t->f t≠0/\D.eval (t:ℂ)≠0/\D.eval (t:ℂ)*f
 (t+1)=N.eval (t:ℂ)*f t
private def ms2_w (N D : lg) (z : ℂ) := gd (fun t:ℕ=>N.eval (t:ℂ)/D.eval (t:ℂ)) gf (nhds z)
private def ms2_t (Z L : ℕ) (G : ℕ -> ℕ -> ℂ):=∃(N D:lg) (ρ:ℝ) (T:ℕ),1 < ρ/\N≠0/\D≠0/\ms2_E T N D
 (fun t=>G (Z*t) (L*t))/\ms2_w N D ρ
private def ms2_I (r s : ℚ) (B Z L : ℕ) (F : ℕ -> ℕ -> ℂ):=∃(f:lg) (α β:ℝ),
 ((α=0/\β=0)\/(α:ℂ)*(2*Z:ℕ)+β*(2*L:ℕ)≠0)/\∀a b:ℕ,B≤b->r*b<a->a<s*b-> F a b=f.eval
  ((α:ℂ)*(2*a:ℕ)+β*(2*b:ℕ))
private def ms2_V (r s : ℚ) (B : ℕ) (F : ℕ -> ℕ -> ℂ):=∃(p q:lg) (u v w z:ℝ),∀a b:ℕ,B≤b->r*b < a->a
 < s*b-> F a b=p.eval ((u:ℂ)*(2*a:ℕ)+v*(2*b:ℕ))*q.eval ((w:ℂ)*(2*a:ℕ)+z*(2*b:ℕ))
private def ms2_L (r s : ℚ) (Z L : ℕ):=1≤L/\∀t,1≤t->r*(L*t:ℕ)<(Z*t:ℕ)/\((Z*t:ℕ):ℚ) < s*(L*t:ℕ)
private def ms2_D (r s : ℚ) (B : ℕ) (F : ℕ -> ℕ -> ℂ) : ℝ × ℝ:=@dite _ (ms2_B r s B F)
 (Classical.propDecidable _) (fun h=>(h.choose_spec.choose,h.choose_spec.choose_spec.choose)) fun
  _=>(0,0)
private lemma ms2_e5 (R : lg) (c : ℂ) (i : ℕ) : (R.comp (C c*X)).coeff i=R.coeff i*c^i:=by
 conv_lhs=>rw[jr R,Polynomial.sum_comp]
 simp only[mul_comp,C_comp,pow_comp,X_comp,mul_pow,<-C_pow,<-eF,<-C_mul]
 rw[finsetSum_coeff];simp only[cI,cJ,mul_ite,eo,ms2_b];by_cases a:i<ms2_U R+1
 · rw[io i (fun _ _ h=>if_neg h.symm) (jf (gQ a)),if_pos rfl]
 · have e:=Nat.lt_of_succ_le (not_lt.mp a)
   rw[sum_eq_zero fun _ hj=>if_neg (ne_of_gt (gC (Nat.lt_succ_iff.mp (je hj)) e)),gk e,ms2_a]
private lemma ms2_n (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℂ)≠0:=OfNat.ofNat_ne_zero n
private lemma ms2_l (n : ℕ) [n.AtLeastTwo] : -(OfNat.ofNat n : ℂ)≠0:=neg_ne_zero.mpr (ms2_n n)
private lemma ms2_j : (1 : ℂ)≠0:=one_ne_zero
private lemma ms2_T : (3 : ℂ)≠0:=ms2_n 3
private lemma ms2_Z : -(6 : ℂ)≠0:=ms2_l 6
private lemma ms2_d {P : lg} {d : ℕ} (h : ms2_U P = d) (k : ℕ) : P.coeff (d+(k+1))=0:=gk (h ▸
 Nat.lt_add_of_pos_right (Nat.succ_pos k))
private lemma ms2_dt (g : lm -> lm -> ℂ) : det g=g 0 0*g 1 1 - g 0 1*g 1 0:=iO g
private lemma ms2_zp (n : ℕ) : (0 : ℂ)^(n+1)=0:=zero_pow (Nat.succ_ne_zero n)
private lemma ms2_n0 {n : ℕ} (h : 1 ≤ n) (e : n = 0) : False:=by cases e;cases h
private lemma ms2_lx {u : lj} (h : u.2 = 0) : ol (1,0) u:=by rw[ol,en,h,ms2_a]
private lemma ms2_ly {u : lj} (h : u.1 = 0) : ol (0,1) u:=by rw[ol,ms2_a,en,h]
private lemma ms2_h2 (a b c t x y : ℂ) : a*(t*x)^2+b*(t*x)*(t*y) +
 c*(t*y)^2=t^2*(a*x^2+b*x*y+c*y^2):=by ring
private lemma ms2_h4 (u v t x y : ℂ) : t*x*(t*y)^2*(v*(t*x)+u*(t*y)) = t^4*(x*y^2*(v*x+u*y)):=by
 ring
private lemma ms2_ce (c a x : ℂ) (P : lg) : (C c * P.comp (X + C a)).eval x=c*P.eval (x + a):=by
 rw[cx,ms2_1,ms2_f,cy,ms2_3,ms2_1]
private lemma ms2_cx (c x : ℂ) (P : lg) : (P.comp (C c*X)).eval x=P.eval (c*x):=by
 rw[ms2_f,cx,ms2_1,ms2_3]
private lemma ms2_2t (u v : ℂ) (Z L t : ℕ) : u*(2*(Z*t) : ℕ)+v*(2*(L*t) :
 ℕ)=(u*(2*Z:ℕ)+v*(2*L:ℕ))*t:=by
 rw[<-Nat.mul_assoc,<-Nat.mul_assoc,bS (2*Z),bS (2*L),add_mul,eF,eF]
private lemma ms2_0 {x y a b : ℂ} (h : a = b) (e : x - y = a - b) : x=y:=ms2_e.mp (e.trans
 (ms2_e.mpr h))
private lemma ms2_A (a b c d e : ℂ) (h : ∀ t, a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 = 0) :
 a=0/\b=0/\c=0/\d=0/\e=0:=by
 have f:=h 0;rw[ms2_zp,ms2_zp,ms2_zp,ms2_b,ms2_b,ms2_b,ms2_b,eu,eu,eu,eu] at f
 have p:=h 1;have q:=h (-1);have r:=h 2;have s:=h (-2);rw[f,ev] at p q r s
 have n:=ms2_n 12;have m:=ms2_n 24;exact⟨f,ms2_8 (by linear_combination 8*p-8*q-r+s:12*b=0) n,
  ms2_8 (by linear_combination 16*p+16*q-r-s:24*c=0) m,
  ms2_8 (by linear_combination r-s-2*p+2*q:12*d=0) n,
  ms2_8 (by linear_combination r+s-4*p-4*q:24*e=0) m⟩
private lemma ms2_M (a b c : ℂ) (h : ∀ t, a + b * t + c * t ^ 2 = 0) : a=0/\b=0/\c=0:=
 let ⟨p,q,r,_,_⟩:=ms2_A a b c 0 0 fun t=>by rw[ms2_a,ms2_a,eu,eu];exact h t
 ⟨p,q,r⟩
private lemma ms2_z (a b c d : ℂ) (h : ∀ t, a + b * t + c * t ^ 2 + d * t ^ 3 = 0) :
 a=0/\b=0/\c=0/\d=0:=let ⟨p,q,r,s,_⟩:=ms2_A a b c d 0 fun t=>by rw[ms2_a,eu];exact h t
 ⟨p,q,r,s⟩
private lemma ms2_x (P Q : lg) (u v : lj) (x y : ℂ) : ms2_g P Q u v 1 x y= P.coeff 0*Q.coeff
 1*(v.1*x+v.2*y)+P.coeff 1*Q.coeff 0*(u.1*x+u.2*y):=by
 rw[ms2_g,dH,dH,dI,ev,tsub_self,ms2_5,ms2_5,ms2_9,ms2_9,eo,eo]
private lemma ms2_i (P Q : lg) (u v : lj) (x y : ℂ) : ms2_g P Q u v 3 x y= P.coeff 0*Q.coeff
 3*(v.1*x+v.2*y)^3+P.coeff 1*Q.coeff 2*(u.1*x+u.2*y)*(v.1*x+v.2*y)^2+ P.coeff 2*Q.coeff
 1*(u.1*x+u.2*y)^2*(v.1*x+v.2*y)+P.coeff 3*Q.coeff 0*(u.1*x+u.2*y)^3:=by
 rw[ms2_g,dH,dH,dH,dH,dI,ev,tsub_self,ms2_5,ms2_5,ms2_9,ms2_9,eo,eo]
private lemma ms2_oT (g f : ℂ) (P Q R S : lg) (o Z O L : lj) (z : ms2_U P + ms2_U Q = 4) (D : ms2_U
 R + ms2_U S = 4) (n m l : ℂ -> ℂ -> ℂ) (q : ∀ t x y, n (t * x) (t * y) = t * n x
 y) (p : ∀ t x y, m (t * x) (t * y) = t ^ 2 * m x y) (f4 : ∀ t x y, l (t * x) (t * y) = t ^ 4 * l x
 y) (r : ∀ x y, g * P.eval (o.1 * x + o.2 * y) * Q.eval (Z.1 * x + Z.2 * y) + f * R.eval (O.1 * x +
 O.2 * y) * S.eval (L.1 * x + L.2 * y) = 27 / 2 + n x y + m x y + l x y) : ms2_h g f P Q R S o Z O L
 0 0 0=27/2/\(∀x y,ms2_h g f P Q R S o Z O L 1 x y=n x y)/\ (∀x y,ms2_h g f P Q R S o Z O L 2 x y =m
 x y)/\(∀x y,ms2_h g f P Q R S o Z O L 3 x y=0)/\ ∀x y,g*ms2_O P*ms2_O Q*(o.1*x+o.2*y)^ms2_U
 P*(Z.1*x+Z.2*y)^ms2_U Q+
 f*ms2_O R*ms2_O S*(O.1*x+O.2*y)^ms2_U R*(L.1*x+L.2*y)^ms2_U S=l x y:=by
 have v (A B:lg) (u c:lj) (hd:ms2_U A+ms2_U B=4) (x y t:ℂ): A.eval (u.1*(t*x)+u.2*(t*y))*B.eval
  (c.1*(t*x)+c.2*(t*y))=∑k∈range 5,ms2_g A B u c k x y*t^k:=by
  let a:=u.1*x+u.2*y;let b:=c.1*x+c.2*y;let F:=A.comp (C a*X)*B.comp (C b*X)
  have dc (T:lg) (k:ℂ):(T.comp (C k*X)).natDegree≤ms2_U T:=by
   have:=Nat.mul_le_mul_left (ms2_U T) ((natDegree_C_mul_le k X).trans_eq aE)
   exact natDegree_comp_le.trans (by rwa[eo] at this)
  have e:ms2_U F<5:=jN (natDegree_mul_le.trans ((Nat.add_le_add (dc A a) (dc B b)).trans_eq hd))
  have E (k:lj):k.1*(t*x)+k.2*(t*y)=(k.1*x+k.2*y)*t:=by rw[add_mul,eF,eF,eG x,eG y]
  rw[show A.eval _*B.eval _=F.eval t by rw[cx,ms2_cx,ms2_cx,E u,E c],eval_eq_sum_range' e];refine gF
   rfl fun k _=>gH (·*t^k) ?_
  rw[coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(A.comp (C a*X)).coeff i*(B.comp (C
   b*X)).coeff j) k,ms2_g];exact gF rfl fun i _=>by rw[ms2_e5,ms2_e5,mul_mul_mul_comm,<-eF]
 have w (A B:lg) (a b:ℂ) (hd:ms2_U A+ms2_U B=4):(∑i∈range 5,A.coeff i*B.coeff (4-i)*a^i*b^(4-i))=
   ms2_O A*ms2_O B*a^ms2_U A*b^ms2_U B:=by
  rw[io (ms2_U A)]
  · rw[<-hd,Nat.add_sub_cancel_left,cP,cP]
  · intro i _ av;rcases ij av with h|h
    · rw[gk (Nat.lt_sub_of_add_lt ((eH _ _).trans hd▸Nat.add_lt_add_left h _)),ms2_b,ms2_a,ms2_a]
    · rw[gk h,ms2_a,ms2_a,ms2_a]
  · exact jf (gQ (jN (hd▸kK _ _)))
 have s (x y:ℂ):=ms2_A (ms2_h g f P Q R S o Z O L 0 x y-27/2) (ms2_h g f P Q R S o Z O L 1 x y-n x
  y) (ms2_h g f P Q R S o Z O L 2 x y-m x y)
  (ms2_h g f P Q R S o Z O L 3 x y) (ms2_h g f P Q R S o Z O L 4 x y-l x y) fun t=>by
   have d:=r (t*x) (t*y);rw[q,p,f4,eF g,v P Q o Z z,dH,dH,dH,dH,dH,dI,ev,eF f,v R S O L D,dH,dH,
    dH,dH,dH,dI,ev] at d;dsimp only[ms2_h];exact ms2_0 d (by ring)
 exact⟨gS (s 0 0).1,fun x y=>gS (s x y).2.1,fun x y=>gS (s x y).2.2.1,fun x y=>(s x y).2.2.2.1,fun x
  y=>by
   have u:=(s x y).2.2.2.2;dsimp only[ms2_h,ms2_g] at u
   rw[w _ _ _ _ z,w _ _ _ _ D,<-eF,<-eF,<-eF,<-eF,<-eF,<-eF] at u;exact gS u⟩
private lemma ms2_P {d e : ℂ} {P Q R S : lg} {o Z O L : lj} (h1 : ms2_U P + ms2_U Q = 4) (h2 : ms2_U
 R + ms2_U S = 4) (h : ∀ x y, d * P.eval (o.1 * x + o.2 * y) * Q.eval (Z.1 * x + Z.2 * y) + e *
  R.eval (O.1 * x + O.2 * y) * S.eval (L.1 * x + L.2 * y) =
  ms2_q x y) : ms2_J d e P Q R S o Z O L:=
 ms2_oT d e P Q R S o Z O L h1 h2 (fun x _=> -6*x) (fun x y=> -3/4*x^2+25/2*x*y-6*y^2) (fun x
  y=>x*y^2*(3*x-2*y)) (fun t x _=>by rw[<-eF,eG (-6),eF])
  (fun t x y=>by rw[ms2_a3,ms2_a3,<-ms2_R 6,<-ms2_R 6];exact ms2_h2 _ _ _ t x y)
  (fun t x y=>by rw[ms2_a3,ms2_a3,<-ms2_R 2,<-ms2_R 2];exact ms2_h4 _ _ t x y)
  fun x y=>by have:=h x y;dsimp only[ms2_q] at this;exact ms2_0 this (by ring)
private lemma ms2_G (P : lg) (h : ms2_U P = 1) (hl : ms2_O P = 1) : ∃a:ℂ,∀t,P.eval t=t+a:=⟨P.coeff
 0,fun t=>by unfold ms2_U at h;rw[cW,h,dH,sum_range_one,(h▸hl:P.coeff 1=1),ms2_5,ms2_9,eo,en,eH]⟩
private lemma ms2_C (P : lg) (h : ms2_U P = 2) (hl : ms2_O P = 1) : ∃a b:ℂ,∀t,P.eval t=t^2+a*t+b:=
 ⟨P.coeff 1,P.coeff 0,fun t=>by
  unfold ms2_U at h;rw[cW,h,dH,dH,dH,dI,ev,(h▸hl:P.coeff 2=1),ms2_5,ms2_9,eo,en,eH,<-add_assoc,
   add_right_comm]⟩
private lemma ms2_F (P : lg) (h : ms2_U P = 3) (hl : ms2_O P = 1) : ∃a b c:ℂ,∀t,P.eval
 t=t^3+a*t^2+b*t+c:=
 ⟨P.coeff 2,P.coeff 1,P.coeff 0,fun t=>by
  unfold ms2_U at h;rw[cW,h,dH,dH,dH,dH,dI,ev,(h▸hl:P.coeff 3=1),ms2_5,ms2_9,eo,en,eH _ (t^3),
   <-add_assoc,add_right_comm,<-add_assoc,add_right_comm]⟩
private lemma ms2_e9 (x y : ℂ) : 12*ms2_y ![x - 1,y - 3/2] (n8 2)=ms2_q x y:=by
 have h:ms2_y ![x,y] ot=12*ms2_y ![x-1,y-3/2] (n8 2):=by
  rw[ot,eh,j1,op];exact gH (fun g=>12*ms2_y g (n8 2)) (funext fun
  | ⟨0,_⟩=>by rw[Fin.zero_eta,ms2_o,ms2_6,j2,j1,ms2_o,ms2_o]
  | ⟨1,_⟩=>by rw[Fin.mk_one,ms2_k,ms2_o,ms2_6,j2,j1,ms2_k,ms2_o,ms2_k,ms2_o])
 rw[ou] at h;simp only[ef,ms2_6,eh,map_pow,j1,j2,ms2_o,ms2_k] at h;exact h.symm
private lemma ms2_o0 {h : lj} (c : h.1 ≠ 0) (p q u v : ℂ) (P Q R S : lg)
 (e : ∀ x y, p * P.eval (h.1 * x + h.2 * y) * Q.eval (u * y) + q * R.eval (h.1 * x + h.2 * y) *
 S.eval (v * y) = ms2_q x y) : False:=by
 let L (A:lg) (w:lj):=A.comp (X+C (w.1+3/2*w.2))
 refine oy 2 (ip 2) h (0,1) (c ∘ gH Prod.fst) (ms2_j ∘ gH Prod.snd)
  (fun z=>c (by rwa[ol,eo,ms2_b] at z)) (C (p/12)*L P h) (L (Q.comp (C u*X)) (0,1))
  (C (q/12)*L R h) (L (S.comp (C v*X)) (0,1)) (gu (nN _ 1 1 fun a b _ _=>?_))
 have Z:=ms2_e9 (a+1) (b+3/2);rw[add_sub_cancel_right,add_sub_cancel_right,<-e] at Z
 have E A (w:lj) x:(L A w).eval x=A.eval (x+(w.1+3/2*w.2)):=by rw[ms2_f,cy,ms2_3,ms2_1]
 rw[ms2_6,ms2_e,ms2_7,ms2_ce,ms2_ce,E,E,ms2_cx,ms2_cx,ms2_a,ev,ev,en,eo,
  show h.1*(a:ℂ)+h.2*b+(h.1+3/2*h.2)=h.1*(a+1)+h.2*(b+3/2) by ring]
 linear_combination Z/12
private lemma ms2_2a {k0 T b0 u v : ℂ} {L : lj} {e0 : ℕ} (l : k0 ≠ 0) (ah : T ≠ 0) (hv : v ≠ 0)
 (r3 : e0 ≤ 3) (ht : ∀ t, k0 * (1 + b0 * t) ^ 3 + T * t ^ e0 * (L.2 + L.1 * t) ^ (3 - e0) = u + v *
 t) : (b0=0->L.1=0)/\(b0≠0->1≤e0):=by
 refine⟨fun a4=>?_,fun a4=>?_⟩
 · have g t:k0+T*t^e0*(L.2+L.1*t)^(3-e0)=u+v*t:=by have z:=ht t;rwa[a4,ms2_a,eu,ms2_4,eo] at z
   rcases e0 with _|_|_|e0
   · obtain⟨_,p,_,q⟩:=ms2_z (k0+T*L.2^3-u) (3*T*L.2^2*L.1-v) (3*T*L.2*L.1^2) (T*L.1^3) fun t=>ms2_0
      (g t) (by ring)
     rw[gs (ms2_8 q ah),ms2_b,zero_sub,neg_eq_zero] at p;exact gZ (hv p)
   · exact gs (ms2_8 ((ms2_z (k0-u) (T*L.2^2-v) (2*T*L.2*L.1) (T*L.1^2) fun t=>ms2_0 (g t) (by
      ring)).2.2.2) ah)
   · exact gZ (hv (neg_eq_zero.mp (ms2_z (k0-u) (-v) (T*L.2) (T*L.1) fun t=>ms2_0 (g t) (by
    ring)).2.1))
   · rw[show e0=0 by omega] at g
     exact gZ (hv (neg_eq_zero.mp (ms2_z (k0-u) (-v) 0 T fun t=>ms2_0 (g t) (by ring)).2.1))
 · by_contra r;have le:e0=0:=Nat.eq_zero_of_not_pos r
   obtain⟨_,d,c,a⟩:=ms2_z (k0+T*L.2^3-u) (3*k0*b0+3*T*L.2^2*L.1-v) (3*k0*b0^2+3*T*L.2*L.1^2)
    (k0*b0^3+T*L.1^3) fun t=>by have z:=ht t;rw[le,ms2_5,eo] at z;exact ms2_0 z (by ring)
   have s:L.1≠0:=fun h=>gq l (gr 3 a4) (by rwa[h,ms2_zp,ms2_b,eu] at a)
   rw[show L.1=b0*L.2 from gv (gq ms2_T (gq ah (gr 2 s))) (by linear_combination 3*a-b0*c)]
    at d c
   have z:k0+T*L.2^3=0:=gv (gq ms2_T (gr 2 a4)) (ms2_0 c (by ring))
   exact hv (by linear_combination 3*b0*z-d)
private lemma ms2_o2 {u v U V : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (aD : U ≠ 0) (h1 Z : ℂ -> ℂ -> ℂ) (aI :
 ∀ s a b, h1 (s * a) (s * b) = s * h1 a b) (W : ∀ s a b, Z (s * a) (s * b) = s ^ 2 * Z a b)
 (aJ : ∀ y, h1 0 y + Z 0 y = V * y + U * y ^ 2) (hk : V ≠ 0 \/ (V = 0 /\ u = -2 /\ v = 3 /\ U = -6
 /\ Z 1 0 = -3 / 4 /\ Z 1 1 = 23 / 4)) {O T : ℂ} {P Q R S : lg} {o L : lj} (ai : O ≠ 0) (ah : T ≠ 0)
 (ar : ms2_U P = 1) (hR : 1 ≤ ms2_U R) (hm : ms2_m P Q R S) (a4 : o.2 ≠ 0) (aA : L.2 ≠ 0)
 (am : ∀ z y, O * P.eval z * Q.eval (o.1 * z + o.2 * y) + T * R.eval z * S.eval (L.1 * z + L.2 * y)
 = z * y ^ 2 * (v * z + u * y) + Z z y + h1 z y + 27 / 2) (aj : o.1 = 0 -> L.1 = 0 ->
 False) : False:=by
 obtain⟨N,ap,a8,a6,a7,a5⟩:=hm;unfold ms2_U at N ap ar hR;unfold ms2_O at a8 a6 a7 a5
 have h4:=(ms2_oT O T P Q R S (1,0) o (1,0) L N ap h1 Z (fun z y=>z*y^2*(v*z+u*y)) aI W (ms2_h4 u v)
  fun z y=>by dsimp only;rw[en,ms2_a,eu,am z y];ring).2.2.2.2
 have ht t: O*o.2^3*(1+o.1/o.2*t)^3+T*t^(ms2_U R-1)*(L.2+L.1*t)^(3-(ms2_U R-1))= u+v*t:=by
  have aM:C (O*o.2^3)*(1+C (o.1/o.2)*X)^3+C T*X^(ms2_U R-1)*(C L.2+C L.1*X)^ (3-(ms2_U R-1))=C u+C
   v*X:=gu<|nM _ 1 fun n hn=>by
   have E:=h4 (n:ℂ) 1;simp only[a8,a6,a7,a5,ar,(ms2_X (ar▸N):Q.natDegree=3),
    show S.natDegree=3-(R.natDegree-1) by clear*- hR ap;omega,en,eu,eo,ms2_9] at E
   rw[show o.1*(n:ℂ)+o.2=o.2*(1+o.1/o.2*(n:ℂ)) by rw[eI,eo,<-eF,j0 _ a4,eH],show (n:ℂ)^(ms2_U
    R)=(n:ℂ)*(n:ℂ)^(ms2_U R-1) by rw[<-pow_succ',Nat.sub_add_cancel hR]]
    at E;simp only[cz,cy,cx,cC,ms2_1,ms2_3,cG]
   exact ms2_e.mpr (gv (gn (iG hn)) (ms2_0 E (by ring)))
  simpa only[cy,cx,cC,ms2_1,ms2_3,cG] using gH (eval t) aM
 let k0:=O*o.2^3;let e0:=ms2_U R-1;let b0:=o.1/o.2
 have l:k0≠0:=gq ai (gr 3 a4);have r3:e0≤3:=Nat.sub_le_of_le_add (Nat.le.intro ap)
 have av:=ms2_2a l ah hv r3 ht
 have aw:b0≠0:=fun h0=>aj (af (div_eq_zero_iff.mp h0) a4) (av.1 h0)
 obtain⟨c,ao⟩:=ms2_G P ar a8;obtain⟨A,B,D,hq⟩:=ms2_F Q (ms2_X (ar▸N)) a6
 obtain⟨hd1,⟨he,_,_,_,_⟩| ⟨he,_,hb1,Y,a1⟩⟩:=oD k0 T b0 L.2 L.1 u v e0 ah hu hv aw (av.2 aw) r3 ht
 · have dR:=Nat.sub_add_cancel hR▸gH (·+1) he
   obtain⟨_,_,r0,al⟩:=ms2_F R dR a7;obtain⟨s0,ak⟩:=ms2_G S (ms2_X (dR▸ap)) a5
   have f y: O*c*((o.2*y)^3+A*(o.2*y)^2+B*(o.2*y)+D)+T*r0*(L.2*y+s0)=V*y+U*y^2+27/2:=by
    have:=am 0 y;simp only[ao,hq,al,ak,ms2_b,ms2_a,ev,eu] at this;linear_combination this+aJ y
   have an:c=0:=ms2_8 (by
     linear_combination f 2-3*f 1+3*f 0-f (-1):6*(O*o.2^3)*c=0) (gq (ms2_n 6) l)
   have f y:=by have z:=f y;rw[an,ms2_b,ms2_a,ev] at z;exact z
   exact gq ms2_2 aD (by linear_combination 2*f 0-f 1-f (-1))
 · have dR:=Nat.sub_add_cancel hR▸gH (·+1) he
   obtain⟨r1,r0,al⟩:=ms2_C R dR a7;obtain⟨s1,s0,ak⟩:=ms2_C S (ms2_X (dR▸ap)) a5
   let b:=v/(3*u);have hb:b≠0:=jB hv (gq (ms2_n _) hu);have m:v=3*u*b:=(j0 v (gq (ms2_n _) hu)).symm
   have aL:o.1=4*b*o.2:=by rw[(div_eq_iff a4).mp hb1,mul_div_assoc]
   have aK:L.1=8/3*b*L.2:=by rw[Y];dsimp only[b];ring
   let i:=A/o.2;let w:=B/o.2^2;let x:=D/o.2^3;let e:=s1/L.2;let g:=s0/L.2^2
   have hw z y:u*(z+c)*((y+4*b*z)^3+i*(y+4*b*z)^2+w*(y+4*b*z)+x)-
    3*v*(z^2+r1*z+r0)*((y+8/3*b*z)^2+e*(y+8/3*b*z)+g)=
    z*y^2*(v*z+u*y)+Z z y+h1 z y+27/2:=by
    have h:=am z y;rw[ao,hq,al,ak,aL,aK,<-jC A a4,<-jC B (gr 2 a4),<-jC D (gr 3 a4),<-jC s1 aA,<-jC
     s0 (gr 2 aA)] at h
    have fl (p t:ℂ):p*t*z+t*y=t*(y+p*z):=by rw[eI,eH,mul_left_comm,eF]
    have f3 t s:(t*s)^3+i*t*(t*s)^2+w*t^2*(t*s)+x*t^3=t^3*(s^3+i*s^2+w*s+x):=by ring
    change O*o.2^3=u at hd1;rw[fl (4*b) o.2,fl (8/3*b) L.2,f3 o.2,ms2_W L.2,<-eF (O*_),
     mul_right_comm O,hd1,<-eF (T*_),mul_right_comm T,a1,ms2_R,ms2_R,ms2_R,<-ms2_a3] at h;exact h
   clear_value b i w x e g;clear*- hu hv aI W aJ hk hb m c r1 r0 i w x e g hw
   have r z y:u*(z*i*(y+4*b*z)^2+c*(y+4*b*z)^3)-3*v*(z^2*e*(y+8/3*b*z)+r1*z*(y+8/3*b*z)^2)=0:=by
    rw[m];refine ms2_N (?_) (ms2_n 12)
    have eq:z*y^2*(3*u*b*z+u*y)=u*z*(y+4*b*z)^3-9*u*b*z^2*(y+8/3*b*z)^2:=by ring
    have fl (t q:ℂ):t*y+q*(t*z)=t*(y+q*z):=by rw[eI,mul_left_comm]
    have f (t:ℂ):=by have p:=hw (t*z) (t*y);rw[aI,W,ms2_h4,m,eq,fl t (4*b),fl t (8/3*b)] at p;exact
     p
    generalize y+4*b*z=X,y+8/3*b*z=Y at f ⊢;linear_combination -2*f 1+2*f (-1)+f 2-f (-2)
   have G:c=0:=ms2_8 (by have z:=r 0 1;rw[ms2_zp,ms2_b,ms2_b,ms2_b,eu,ms2_4,ms2_4,ms2_a,ms2_a,
    ms2_a,ms2_a,ev,ev,eo,ms2_b,cs] at z;exact z) hu
   have r z y:=by have z:=r z y;rw[G,ms2_a,eu] at z;exact z
   have q:i=0:=ms2_8 (by linear_combination 9*r 1 (-8/3*b):u*(4*b)^2*i=0)
    (gq hu (gr 2 (gq (ms2_n 4) hb)))
   have K:=r 1 (1-8/3*b);have J:=r 1 (-1-8/3*b);rw[q,ms2_b,ms2_a,ms2_b] at K J
   have F:r1=0:=ms2_8 (by linear_combination K+J:-6*v*r1=0) (gq ms2_Z hv)
   have H:e=0:=ms2_8 (by linear_combination K-J:-6*v*e=0) (gq ms2_Z hv);rw[G,q,F,H] at hw
   have j y: -3*v*r0*(y^2+g)=V*y+U*y^2+27/2:=by
    have z:=hw 0 y;rw[ms2_a,eu] at z;linear_combination z+aJ y
   rcases hk with hk1| ⟨rfl,rfl,rfl,rfl,b2,a2⟩
   · exact hk1 (ms2_8 (by linear_combination j (-1)-j 1:2*V=0) ms2_2)
   · have j0:=j 0;have k:r0=2/3:=gS (ms2_8 (by linear_combination j 1-j0:-9*(r0-2/3)=0) (ms2_l 9))
     rw[gS (ms2_8 (by linear_combination m:6*(b- -1/2)=0) (ms2_n 6)),k,
      gS (ms2_8 (by rw[k] at j0;linear_combination j0:-6*(g- -9/4)=0) ms2_Z)] at hw
     have d y:-24*w*(y-2)-72*y^2+192*y+115=12*Z 1 y:=by
      have f (t:ℂ):=by have z:=hw (t*1) (t*y);rw[aI,W,eo] at z;exact z
      linear_combination 6*f 1+6*f (-1)-12*f 0
     have M:=d 0;have I:=d 1;rw[b2] at M;rw[a2] at I;exact ms2_n 208 (by linear_combination 2*I-M)
private lemma ms2_ya {T A B m O L K Y M r d : ℂ} (J : d ≠ 0) (aT : O ≠ 0) (ah : L ≠ 0)
 (b : ∀ y, (y ^ 2 + T * y + A) * (y ^ 2 + K * y + Y) - (y ^ 2 + B * y + m) * (y ^ 2 + M * y + r) +
  (-6 * y ^ 2 + 27 / 2) * d = 0 /\ O * (y ^ 2 + T * y + A) * (2 * y + K) - L * (y ^ 2 + B * y + m)
  * (2 * y + M) + (-2 * y ^ 3 + 25 / 2 * y - 6) * d = 0 /\ O ^ 2 * (y ^ 2 + T * y + A) - L ^ 2 *
  (y ^ 2 + B * y + m) + (3 * y ^ 2 - 3 / 4) * d = 0) : ms2_s O L:=by
 obtain⟨aX,bx,aW,bw⟩:=ms2_z (A*Y-m*r+27/2*d) (T*Y+A*K-(B*r+m*M))
  (Y+T*K+A-(r+B*M+m)-6*d) (T+K-(B+M)) fun y=>ms2_0 (b y).1 (by ring)
 obtain⟨bi,bu,bt,br⟩:=ms2_z (O*A*K-L*m*M-6*d) (O*(2*A+T*K)-L*(2*m+B*M)+25/2*d)
  (O*(2*T+K)-L*(2*B+M)) (2*O-2*L-2*d) fun y=>ms2_0 (b y).2.1 (by ring)
 obtain⟨bq,c3,bp⟩:=ms2_M (O^2*A-L^2*m-3/4*d) (O^2*T-L^2*B) (O^2-L^2+3*d) fun y=>ms2_0 (b y).2.2
  (by ring);clear b
 have Q:d=O-L:=(gS (ms2_8 (by rwa[<-mul_sub,<-mul_sub] at br) ms2_2)).symm
 have s:O*L≠0:=gq aT ah;clear br aT;set p:=O*L with hp;clear_value p
 have I:O+L= -3:=eq_neg_of_add_eq_zero_left (ms2_N (by rwa[sq_sub_sq,<-Q,<-add_mul] at bp) J)
 clear bp;have c:d^2=9-4*p:=by rw[Q,hp];linear_combination (O+L-3)*I
 have aN:O=(-3+d)/2:=by rw[Q];linear_combination I/2
 have aL:L=(-3-d)/2:=by rw[Q];linear_combination I/2
 let k:=T/L^2;have ai:T=L^2*k:=(j0 _ (gr 2 ah)).symm;clear_value k
 have an:B=O^2*k:=gv (gr 2 ah) (by rw[<-gS c3,ai,<-eF,eG (O^2),eF])
 rw[ai,an] at bw bt;have am:K=L*d*k:=gv J (by rw[Q];linear_combination bt-L*bw)
 have n:M= -O*d*k:=by rw[am,Q] at bw;rw[Q];linear_combination -bw
 clear bw;set m0:ℂ:=25/4+1/2*k^2*p*(9-2*p) with j;clear_value m0
 have t:O*A-L*m= -m0*d:=by
  rw[ai,an,am,n] at bu;rw[j,hp];linear_combination (bu-k^2*d*O*L*(O+L-3)*I)/2
 clear bu;have F:A=(3/4*L+m0*L^2)/p:=by
  rw[jE s];exact gv J (by rw[hp];rw[Q] at bq t ⊢;linear_combination L*bq-L^2*t)
 have bc:m=(3/4*O+m0*O^2)/p:=by
  rw[jE s];exact gv J (by rw[hp];rw[Q] at bq t ⊢;linear_combination O*bq-O^2*t)
 have b5:k≠0:=fun h=>gq ms2_Z J (by
  rwa[am,n,h,ms2_b,ms2_b,ms2_b,ms2_b,cs,zero_sub,<-ms2_R] at bi)
 set w1:=6*d-(A-m)-(T*K-B*M) with f;set w2:=-d*(L*A+O*m) with i;clear_value w1 w2
 have aM:L^2*Y-O^2*r=w2:=gv b5 (by rw[i];rw[ai,an,am,n] at bx;exact ms2_0 bx (by ring))
 have l:3*d≠0:=gq ms2_T J
 have S:Y=(-O^2*w1+w2)/(3*d):=by rw[jE l,f];rw[Q] at aW ⊢;linear_combination aM-O^2*aW+(O-L)*Y*I
 have R:r=(w2-L^2*w1)/(3*d):=by rw[jE l,f];rw[Q] at aW ⊢;linear_combination aM-L^2*aW+(O-L)*r*I
 clear aM aW;have N:=oL p d k s J c
 have h1:(d/2)*(k*(9-2*p)-1)*(p*k^2*(9-2*p)+p*k+12)=0:=by rw[<-bi,am,n,F,bc,j,aN,aL];exact N.1.symm
 have h2:4*p^2*(-12*d)=9*d*(3-p)*(p*k^2*(9-2*p)+p*k+12)*(p*k^2*(9-2*p)-p*k+12):=by
  rw[show -12*d=A*Y-m*r+3/2*d by linear_combination -aX,S,R,f,i,ai,an,am,n,F,bc,j,aN,aL];exact N.2.1
 clear*- s J hp I h1 h2
 have bE:p*k^2*(9-2*p)+p*k+12≠0:=fun h0=>gq (gq (ms2_n 4) (gr 2 s)) (gq (ms2_l 12) J) (by
  rwa[h0,ms2_b,ms2_a] at h2)
 have E:k*(9-2*p)=1:=gS (ms2_8 (ms2_N h1 bE) (jB J ms2_2))
 rw[show p*k^2*(9-2*p)=p*k by rw[sq,<-eF,eF (p*k),E,eo]] at h2
 exact⟨I,hp▸gv (gq (ms2_n 24) J) (by linear_combination (9-2*p)*h2+216*d*(3-p)*p*E)⟩
private lemma ms2_y1 {Pr : Prop} {d1 W T A bj bk B m aJ aY : ℂ} {Z o : lj} (aS : d1 ≠ 0) (av : W ≠
 0) (b2 : Z.1 ≠ 0) (a2 : o.1 ≠ 0) (U : Pr -> ms2_r Z /\ ms2_r o) (V : ∀ x y, d1 * (y ^ 2 + T * y +
 A) * ((Z.1 * x + Z.2 * y) ^ 2 + bj * (Z.1 * x + Z.2 * y) + bk) + W * (y ^ 2 + B * y + m) * ((o.1
 * x + o.2 * y) ^ 2 + aJ * (o.1 * x + o.2 * y) + aY) = ms2_q x y) : ∃x y,ms2_s x
 y/\(Pr->x.im=0/\y.im=0):=by
 have e y:=V 0 y;dsimp only[ms2_q] at e;have q:d1*Z.2^2+W*o.2^2=0:=ms2_8 (by
  linear_combination 6*e 0-4*e 1-4*e (-1)+e 2+e (-2):24*(d1*Z.2^2+W*o.2^2)=0) (ms2_n 24)
 have ao:Z.2≠0:=fun h0=>by
  have P:=gs (ms2_8 (by rwa[h0,ms2_zp,ms2_b,ev] at q) av)
  have g y:=by have z:=V 1 y;rw[h0,P,ms2_a,eu,eu,eo,eo,ms2_q] at z;exact z
  exact ms2_n 12 (by linear_combination g 2-3*g 1+3*g 0-g (-1))
 have aw:o.2≠0:=fun h0=>gq aS (gr 2 ao) (by rwa[h0,ms2_zp,ms2_b,eu] at q)
 let O:=Z.1/Z.2;let L:=o.1/o.2;have aT:O≠0:=jB b2 ao;have ah:L≠0:=jB a2 aw
 have u (hr:Pr):O.im=0/\L.im=0:=by
  have D (z w:ℂ) (hz:z.im=0) (hw:w.im=0):(z/w).im=0:=by
   rw[show z=(z.re:ℂ) from kE rfl hz,show w=(w.re:ℂ) from kE rfl hw,<-Complex.ofReal_div,q4]
  exact⟨D _ _ (U hr).1.1 (U hr).1.2,D _ _ (U hr).2.1 (U hr).2.2⟩
 have G:Z.1=O*Z.2:=(jC _ ao).symm;have H:o.1=L*o.2:=(jC _ aw).symm
 let K:=bj/Z.2;let Y:=bk/Z.2^2;let M:=aJ/o.2;let r:=aY/o.2^2;let a:=d1*Z.2^2;let d:=-a⁻¹
 have v:a≠0:=gq aS (gr 2 ao);have J:d≠0:=neg_ne_zero.mpr (gW v)
 have hq:W*o.2^2= -a:=eq_neg_of_add_eq_zero_right q
 have fl (u z x y:ℂ):u*z*x+z*y=z*(u*x+y):=by rw[eI,mul_left_comm,eF]
 have b y:=let py:=y^2+T*y+A;let ry:=y^2+B*y+m
  ms2_M (py*(y^2+K*y+Y)-ry*(y^2+M*y+r)+(-6*y^2+27/2)*d)
   (O*py*(2*y+K)-L*ry*(2*y+M)+(-2*y^3+25/2*y-6)*d) (O^2*py-L^2*ry+(3*y^2-3/4)*d) fun x=>by
   have z:=gH (·*a⁻¹) (V x y);change (d1*py*_+W*ry*_)*a⁻¹=_ at z
   rw[ms2_q,G,H,<-jC bj ao,<-jC bk (gr 2 ao),<-jC aJ aw,<-jC aY (gr 2 aw),fl O Z.2,fl L o.2,
    ms2_W Z.2,ms2_W o.2,<-eF (d1*_),mul_right_comm d1,<-eF (W*_),mul_right_comm W,hq,ms2_R,ms2_R,
    eF a,eF a,<-ms2_a3,<-mul_sub,eG a,mul_inv_cancel_right₀ v,(neg_neg a⁻¹).symm] at z
   clear_value py ry;exact ms2_0 z (by ring)
 exact⟨O,L,ms2_ya J aT ah b,u⟩
private lemma ms2_o5 {Pr : Prop} {V Y : ℂ} {P Q R S : lg} {Z o : lj} (M : V ≠ 0) (av : Y ≠ 0) (L :
 ms2_U P = 2) (hR : 2 ≤ ms2_U R) (hm : ms2_m P Q R S) (N : Z.1 ≠ 0) (T : o.1 ≠ 0)
 (a1 : Pr -> ms2_r Z /\ ms2_r o) (U : ∀ x y, V * P.eval y * Q.eval (Z.1 * x + Z.2 * y) + Y * R.eval
 y * S.eval (o.1 * x + o.2 * y) = ms2_q x y) : ∃x y,ms2_s x y/\(Pr->x.im=0/\y.im=0):=by
 obtain⟨H,J,n,p,aI,r⟩:=hm;have I:ms2_U Q=2:=ms2_X (L▸H)
 obtain⟨e,j,ha⟩:=ms2_C P L n;obtain⟨l,k,hq⟩:=ms2_C Q I p
 rcases (show ms2_U R=2\/ms2_U R=3\/ms2_U R=4 by
  have:=J.le;clear*- hR this;omega) with E|E|E
 · obtain⟨b1,b0,hb⟩:=ms2_C R E aI;obtain⟨aJ,aY,w⟩:=ms2_C S (ms2_X (E▸J)) r
   exact ms2_y1 M av N T a1 fun x y=>by have z:=U x y;rwa[ha,hq,hb,w] at z
 · let u:=Z.2/Z.1;let v:=o.2/o.1;let b:=V*Z.1^2;let B:=l/Z.1;let i:=k/Z.1^2
   have G:b≠0:=gq M (gr 2 N);obtain⟨d,g,h,z⟩:=ms2_F R E aI;obtain⟨cl,K⟩:=ms2_G S (ms2_X (E▸J)) r
   let a:=Y*o.1;let c:=cl/o.1;have bo:a≠0:=gq av T
   have W y:=ms2_M (b*(y^2+e*y+j)*(u^2*y^2+B*u*y+i)+a*(y^3+d*y^2+g*y+h)*(v*y+c)+6*y^2-27/2)
    (b*(y^2+e*y+j)*(2*u*y+B)+a*(y^3+d*y^2+g*y+h)+2*y^3-25/2*y+6)
    (b*(y^2+e*y+j)-3*y^2+3/4) fun x=>by
     have w:=U x y;rw[ms2_q,ha,hq,z,K,<-jC Z.2 N,<-jC o.2 T,<-jC l N,<-jC k (gr 2 N),<-jC cl T] at w
     dsimp only[u,v,b,B,i,a,c] at w ⊢
     rw[show Z.1*x+u*Z.1*y=Z.1*(x+u*y) by ring,ms2_W Z.1,
      show o.1*x+v*o.1*y+c*o.1=o.1*(x+v*y+c) by ring,<-eF (V*_),mul_right_comm V,<-eF (Y*_),
      mul_right_comm Y] at w;generalize V*Z.1^2*(y^2+e*y+j)=py,Y*o.1*(y^3+d*y^2+g*y+h)=ry at w ⊢
     exact ms2_0 w (by ring)
   clear_value u v b B i a c;clear*- G bo W
   obtain⟨bq,c3,bp⟩:=ms2_M (b*j+3/4) (b*e) (b-3) fun y=>ms2_0 (W y).2.2 (by ring)
   obtain rfl:b=3:=gS bp;obtain rfl:e=0:=ms2_8 c3 G;obtain rfl:j= -1/4:=by linear_combination bq/3
   obtain⟨bi,bu,m,A⟩:=ms2_z (-3/4*B+a*h+6) (-3/2*u+a*g-25/2) (3*B+a*d) (6*u+a+2) fun y=>ms2_0 (W
    y).2.1 (by ring)
   obtain⟨aX,bx,aW,bw,F⟩:=ms2_A (-3/4*i+a*h*c-27/2) (-3/4*B*u+a*(g*c+h*v))
    (3*i-3/4*u^2+a*(d*c+g*v)+6) (3*B*u+a*(c+d*v)) (3*u^2+a*v)
    fun y=>ms2_0 (W y).1 (by ring);clear W G
   have ea:a= -6*u-2:=by linear_combination A
   rw[show B= -(a*d)/3 by linear_combination m/3] at bi bw bx
   have eg:a*g=3/2*u+25/2:=by linear_combination bu
   have fv:=eq_neg_of_add_eq_zero_right F
   have ec:a*c= -d*u*(3*u+2):=by linear_combination bw-d*F+d*u*A
   have ac:a*c= -3/2*u^2:=by
    have p:a^2*d*u+4*(a*g)*(a*c)+4*(a*h)*(a*v)=0:=by linear_combination 4*a*bx
    rw[eg,show a*h= -a*d/4-6 by linear_combination bi,fv,ec,ea] at p;rw[ec]
    exact gv (ms2_n 48) (by linear_combination p)
   have s:-3*a*u^2-96*(a*c)+4*(a*g)*(a*v)-192*a=0:=by linear_combination 16*a*aX+4*a*aW-16*(a*c)*bi
   rw[ac,eg,fv,ea] at s;exact gZ (gq (ms2_n 192) bo (by rw[ea];linear_combination -s))
 · have D:ms2_U S=0:=ms2_X (E▸J)
   obtain⟨_,h1,_,h3,_⟩:=ms2_P (o:=(0,1)) (O:=(0,1)) H J fun x y=>by
    rw[ms2_a x,ev,en y];exact U x y
   have f t: V*(P.coeff 1*(Z.1*t+Z.2)^2+Q.coeff 1*(Z.1*t+Z.2))+Y*R.coeff 3*S.coeff 0=0:=by
    have:=h3 t 1;rw[ms2_h,ms2_i,ms2_i,ms2_d L 0,ms2_d I 0,ms2_d D 0,ms2_d D 1,ms2_d D 2,
     (L▸n:P.coeff 2=1),(I▸p:Q.coeff 2=1)] at this;exact ms2_0 this (by ring)
   have s:P.coeff 1=0:=ms2_8 (by linear_combination f 1+f (-1)-2*f 0:2*V*Z.1^2*_=0)
    (gq (gq ms2_2 M) (gr 2 N))
   have B:Q.coeff 1=0:=ms2_8 (by have u:=f 1;have q:=f (-1);rw[s] at u q;linear_combination u-q:
    2*V*Z.1*_=0) (gq (gq ms2_2 M) N)
   have z:=h1 1 0;rw[ms2_h,ms2_x,ms2_x,ms2_d D 0,B,ms2_b,ms2_a,ev,ms2_b,ms2_b,ms2_a,ev,ms2_b,ms2_b,
    ev,ms2_a,ev,ms2_b,ms2_b,eo] at z;exact gZ (ms2_Z z.symm)
private lemma ms2_o6 {j i : ℂ} {P Q R S : lg} {L O : lj} (G : j ≠ 0) (H : i ≠ 0) (u : ms2_U P =
 1) (J : 1 ≤ ms2_U R) (K : ms2_m P Q R S) (M : L.1 ≠ 0) (N : O.1 ≠ 0) (k : ∀ x y, j * P.eval y *
 Q.eval (L.1 * x + L.2 * y) + i * R.eval y * S.eval (O.1 * x + O.2 * y) = ms2_q x y) : False:=by
 obtain⟨B,D,r,e,s,p⟩:=K;have a:ms2_U Q=3:=ms2_X (u▸B)
 have v:=(ms2_P (o:=(0,1)) (O:=(0,1)) B D fun x y=>by
  rw[ms2_a x,ev,en y];exact k x y).2.2.2.2
 have w:C j*(C L.1+C L.2*X)^3+C i*X^(ms2_U R-1)*(C O.1+C O.2*X)^ms2_U S= C 3*X-C 2*X^2:=gu<|nM _
  1 fun n hn=>by
  have I:=v 1 (n:ℂ);simp only[r,e,s,p,u,a,ev,en,eo,ms2_9] at I
  rw[show (n:ℂ)^ms2_U R=(n:ℂ)*(n:ℂ)^(ms2_U R-1) by rw[<-pow_succ',Nat.sub_add_cancel J]] at I;simp
   only[cz,cy,cx,cC,ms2_1,ms2_3];exact ms2_e.mpr (gv (gn (iG hn)) (ms2_0 I (by ring)))
 have b:=gH (eval 0) w;simp only[cy,cz,cx,cC,ms2_1,ms2_3,ms2_b,eu,zero_pow two_ne_zero,cs] at b;
  by_cases z:2≤ms2_U R
 · rw[zero_pow (Nat.sub_ne_zero_of_lt z),ms2_b,ms2_a,eu] at b;exact gq G (gr 3 M) b
 · have l:ms2_U R=1:=le_antisymm (Nat.lt_succ_iff.mp (not_le.mp z)) J;have m:ms2_U S=3:=ms2_X (l▸D)
   rw[l,m,ms2_5,eo] at b;obtain⟨c,t⟩:=ms2_G P u r;obtain⟨T,U,V,E⟩:=ms2_F Q a e
   obtain⟨F,g⟩:=ms2_G R l s;obtain⟨W,Y,Z,I⟩:=ms2_F S m p
   have f x:=k x 0;simp only[ms2_q,t,E,g,I,ms2_b,eu] at f
   have A:F=c:=gv (gq (ms2_n 6) (gq H (gr 3 N))) (by
   linear_combination f 2-3*f 1+3*f 0-f (-1)-6*c*b)
   have d x:ms2_q x (-c)=0:=by
    have h:=k x (-c);rw[t,g,A,neg_add_cancel,ms2_b,ms2_a,ms2_b,ms2_a,eu] at h;exact h.symm
   unfold ms2_q at d;exact ms2_n 12 (by linear_combination d 1+d (-1)-d 0)
private lemma ms2_u {u v : lj} (h : ol u v) : ol v u:=(eG _ _).trans (h.symm.trans (eG _ _))
private lemma ms2_o8 {u v w : lj} (a : v ≠ (0, 0)) (L : ol u v) (o : ol v w) : ol u w:=by
 dsimp only[ol] at L o ⊢;by_cases h:v.1=0
 · have k:v.2≠0:=fun h'=>a (gY h h');rw[h,ms2_b] at L;rw[h,ms2_a] at o
   rw[ms2_N L k,ms2_8 o.symm k,ms2_a,ms2_b]
 · exact gv h (by rw[<-eF,eG v.1,eF,o,<-eF,L,eG u.2,eF])
private lemma ms2_c {u v : lj} (h : ¬ ol u v) : v.1*u.2 - v.2*u.1≠0:=fun e=>h (ms2_u (gS e))
private lemma ms2_H {u : lj} (h : u.1 ≠ 0) (t : ℂ) : u.1+u.2*t=u.1*(1+u.2/u.1*t):=by rw[eI,eo,<-eF,
 j0 _ h]
private lemma ms2_p {w : lj} {P Q : lg} {U V : lj} (h : (ol w U /\ 1 ≤ ms2_U P) \/ (ol w V /\ 1
 ≤ ms2_U Q)) : 1≤ms2_v w P Q U V:=by
 unfold ms2_v;rcases h with ⟨p,d⟩| ⟨p,d⟩
 · rw[if_pos p];exact d.trans (kK _ _)
 · rw[if_pos p];exact d.trans (Nat.le_add_left _ _)
private lemma ms2_e6 {a b c : ℂ} {P Q R S : lg} {O g o Z u : lj} (i : b ≠ 0) (j : ms2_U R = 2)
 (k : ms2_U S = 2) (f : c * u.1 = -6) (e : c * u.2 = 0) (r : ms2_mv (1, 0) P Q R S O g o Z = 0)
 (d : (u = O /\ 1 ≤ ms2_U P) \/ (u = g /\ 1 ≤ ms2_U Q)) (q : ms2_Q a b P Q R S O g o Z) : False:=by
 have z:u.2=0:=ms2_8 e (left_ne_zero_of_mul fun h=>ms2_Z (f▸h));have s:=q 0 1
 have w:(O.2^ms2_U P)*(g.2^ms2_U Q)=0:=d.elim (fun⟨p,l⟩=>by rw[<-p,z,zero_pow (iG l),ms2_a])
  fun⟨p,l⟩=>by rw[<-p,z,zero_pow (iG l),ms2_b]
 simp only[ms2_a,ev,eo,eF,w,ms2_b,j,k] at s
 exact ms2_n0 (le_min (ms2_p (d.imp (fun⟨p,l⟩=>⟨p▸ms2_lx z,l⟩) fun⟨p,l⟩=>⟨p▸ms2_lx z,l⟩))
  ((gR (ms2_8 s i)).elim (fun h=>ms2_p (gh ⟨ms2_lx (gs h),j▸one_le_two⟩))
   fun h=>ms2_p (gi ⟨ms2_lx (gs h),k▸one_le_two⟩))) r
private lemma ms2_bw {d c : ℂ} {A B C D : lg} {u v U V : lj} (l : c ≠ 0) (m : ms2_U B ≤ 1) (h :
 ms2_U C = 3) (g : ms2_U D = 1) (n : ms2_O C = 1) (k : ms2_O D = 1)
 (e : ¬ ol u U) (j : ¬ ol U V) (i : ∀ x y, ms2_h d c A B C D u v U V 3 x y = 0) : D.coeff 0=0:=by
 let δ:=U.1*u.2-U.2*u.1;have a:c*δ^2≠0:=gq l (gr 2 (ms2_c e))
 have f t: d*(-t*δ)^2*(A.coeff 3*B.coeff 0*(-t*δ)+A.coeff 2*B.coeff 1*(v.1*u.2-v.2*u.1+
  t*(v.1*U.2-v.2*U.1)))+c*δ^2*(D.coeff 0*δ+C.coeff 2*(V.1*u.2-V.2*u.1+t*(V.1*U.2-V.2*U.1)))=0:=by
  have z:=i (u.2+t*U.2) (-u.1-t*U.1);rw[ms2_h,ms2_i,ms2_i,gk (jN m),gk (jN (ms2_a4 m)),ms2_d g 0,
   ms2_d g 1,(h▸n:C.coeff 3=1),(g▸k:D.coeff 1=1)] at z;dsimp only[δ];exact ms2_0 z (by ring)
 have b:C.coeff 2=0:=ms2_8 (ms2_N (by linear_combination 8*(f 1-f (-1))-(f 2-f (-2)):
  12*(c*δ^2)*C.coeff 2*(V.1*U.2-V.2*U.1)=0) (ms2_c j)) (gq (ms2_n 12) a)
 have z:=f 0;rw[b,neg_zero,ms2_a,ms2_zp,ms2_b,ms2_a,ev,ms2_a,eu,eG (D.coeff 0),<-eF] at z
 exact ms2_8 z (gq a (ms2_c e))
private lemma ms2_9a {D A : ℂ} {P Q R S : lg} {O aH o Z : lj} (G : D ≠ 0) (I : A ≠ 0)
 (H : ms2_U P = 4) (rH : 2 ≤ ms2_U R) (mJ : ms2_m P Q R S) (nZ : ¬ ol o Z) (hO : ¬ ol O o)
 (fA : ms2_mv (1, 0) P Q R S O aH o Z = 0) (fB : ms2_mv (0, 1) P Q R S O aH o Z = 0)
 (hj : ms2_J D A P Q R S O aH o Z) (J : ms2_Q D A P Q R S O aH o Z) : False:=by
 obtain⟨_,W,h2,T,_⟩:=hj;obtain⟨Y,N,_,n,f,d⟩:=mJ;have a:ms2_U Q=0:=ms2_X (H▸Y);have b:Q.coeff
  0=1:=a▸n;rcases (show ms2_U R=4\/ms2_U R=3\/ms2_U R=2 by omega) with b1|b1|b1
 · have E:ms2_U S=0:=ms2_X (b1▸N)
   have f0:=J 1 0;simp only[H,a,b1,E,ms2_5,ms2_zp,ms2_a,ms2_b,eu,eo] at f0
   have M:O.1≠0:=fun h=>hO (by
    have z:o.1=0:=gs (ms2_8 (by rwa[h,ms2_zp,ms2_b,ev] at f0) I);rw[ol,h,z,ms2_a,ms2_b])
   have p:o.1≠0:=fun h=>gq G (gr 4 M) (by rwa[h,ms2_zp,ms2_b,eu] at f0)
   let c:=D*O.1^4;let r:=O.2/O.1;let s:=o.2/o.1;have q:c≠0:=gq G (gr 4 M)
   have k:A*o.1^4= -c:=eq_neg_of_add_eq_zero_right f0
   have U:=ms2_A 0 (4*c*(r-s)) (6*c*(r^2-s^2)-3) (4*c*(r^3-s^3)+2) (c*(r^4-s^4)) fun t=>by
    have z:=J 1 t;rw[H,a,b1,E,ms2_5,ms2_5,en,eo,eo,eo,eo,eo,ms2_H M,ms2_H p,mul_pow,mul_pow,
     <-eF D,<-eF A,k] at z;change c*(1+r*t)^4+-c*(1+s*t)^4= _ at z
    clear_value c r s;exact ms2_0 z (by ring)
   clear_value c r s;have e:=U.2.2.1
   rw[show r=s from gS (ms2_8 U.2.1 (gq (ms2_n 4) q)),sub_self,ms2_b,zero_sub] at e
   exact ms2_l 3 e
 · have K:ms2_U S=1:=ms2_X (b1▸N);have q:=ms2_bw I (a.trans_le (iw 1)) b1 K f d hO nZ T
   have f0:=J 1 0;simp only[H,a,b1,K,ms2_5,ms2_9,ms2_zp,ms2_a,ms2_b,eu,eo] at f0
   have p:O.1≠0:=fun h=>ms2_n0 (le_min (ms2_p (gh ⟨ms2_ly h,by rw[H];exact Nat.succ_pos 3⟩))
    ((gR (ms2_8 (by rwa[h,ms2_zp,ms2_b,ev,eF] at f0) I)).elim (fun h'=>ms2_p (gh ⟨ms2_ly (gs
     h'),by rw[b1];exact Nat.succ_pos 2⟩))
     fun h'=>ms2_p (gi ⟨ms2_ly h',by rw[K]⟩))) fB
   have l:o.1^3*Z.1≠0:=fun h=>gq G (gr 4 p) (by rwa[eF A,h,ms2_b,eu] at f0)
   have c:o.1≠0:=fun h=>l (by rw[h,ms2_zp,ms2_a]);have hZ:Z.1≠0:=right_ne_zero_of_mul l
   let r:=O.2/O.1;let x:=o.2/o.1;let y:=Z.2/Z.1;let B:=D*O.1^4;have n:B≠0:=gq G (gr 4 p)
   have k:A*o.1^3*Z.1= -B:=eq_neg_of_add_eq_zero_right f0
   have v:r≠x:=fun he=>hO (by have u:=(div_eq_div_iff p c).mp he;rw[ol,eG O.1,u,eG])
   have eO:∀t,O.1+O.2*t=O.1*(1+r*t):=ms2_H p;have eb:∀t,o.1+o.2*t=o.1*(1+x*t):=ms2_H c
   have j:∀t,Z.1+Z.2*t=Z.1*(1+y*t):=ms2_H hZ
   obtain⟨_,m1,m2,m3,m4⟩:=ms2_A 0 (B*(4*r-3*x-y)) (B*(6*r^2-3*x^2-3*x*y)-3)
    (B*(4*r^3-x^3-3*x^2*y)+2) (B*(r^4-x^3*y)) fun t=>by
     have z:=J 1 t;rw[H,a,b1,K,ms2_5,ms2_9,en,eo,eo,eo,eo,eo,eO,eb,j,mul_pow,mul_pow,<-eF
      D,<-eF A,<-eF (A*_*_),mul_right_comm (A*o.1^3) _ Z.1,k] at z;change B*_ +_= _ at z
     clear_value r x y B;exact ms2_0 z (by ring)
   clear_value r x y B;have M:y=4*r-3*x:=(gS (ms2_8 m1 n)).symm
   rw[M] at m2 m3 m4;have s:6*B*(r-x)^2=3:=ms2_0 m2 (by ring)
   have u:4*B*(r-x)^2*(r+2*x)= -2:=ms2_0 m3 (by ring)
   have U:r= -2*x-1:=by linear_combination u/2-(r+2*x)/3*s
   have b8:y= -11*x-4:=by rw[M,U];ring
   have V:3*x^2+2*x+1=0:=by
    have h':=ms2_8 (ms2_0 m4 (by ring):B*(r-x)^2*(r^2+2*r*x+3*x^2)=0) (gq n (gr 2
     (sub_ne_zero.mpr v)));rw[U] at h';exact ms2_0 h' (by ring)
   let F:=D*P.coeff 2*O.1^2;let L:=A*R.coeff 1*S.coeff 1*o.1*Z.1
   have fn t: F*(1+r*t)^2+L*(1+x*t)*(1+y*t)= -3/4+25/2*t-6*t^2:=by
    have u:=h2 1 t
    rw[ms2_h,ms2_g,ms2_g,dH,dH,dH,dI,dH,dH,dH,dI,ev,tsub_self,ms2_5,ms2_9,eo,ms2_d a 0,ms2_d a 1,
     ms2_d K 0,q,b,eo,eo,eo,eo,eo,eO,eb,j] at u
    dsimp only[F,L];exact ms2_0 u (by ring)
   clear_value F L;have i:=fn 0;have g:=fn 1;have e:=fn (-1)
   rw[U,b8,show L= -F-3/4 by linear_combination i] at g e
   have eu:F= -9*x-17/4:=gv (ms2_n 8) (by linear_combination -(3*x+1)*(g-e)+(12*F+15)*V)
   have c2:120*x+57=0:=by rw[eu] at g e;linear_combination 2*(g+e)+(180*x+50)*V
   rw[show x= -19/40 from gv (ms2_n 120) (by linear_combination c2)] at V
   norm_num at V
 · have E:ms2_U S=2:=ms2_X (b1▸N)
   have v:P.coeff 3=0:=by
    have j:=T o.2 (-o.1);rw[ms2_h,ms2_i,ms2_i,ms2_d a 0,ms2_d a 1,ms2_d a 2,ms2_d b1 0,ms2_d E 0,
     b] at j
    exact ms2_8 (ms2_N (ms2_0 j (by ring):D*P.coeff 3*(O.1*o.2-O.2*o.1)^3=0) (gr 3 (ms2_c fun
     h=>hO (ms2_u h)))) G
   let δ:=Z.1*o.2-Z.2*o.1;have w:A*δ^3≠0:=gq I (gr 3 (ms2_c nZ))
   have i t: -t*(R.coeff 1+S.coeff 1*-t)=0:=gv w (by
    have z:=T (o.2+t*Z.2) (-o.1-t*Z.1);rw[ms2_h,ms2_i,ms2_i,ms2_d a 0,ms2_d a 1,ms2_d a 2,ms2_d b1
     0,ms2_d E 0,v,(b1▸f:R.coeff 2=1),(E▸d:S.coeff 2=1)] at z
    dsimp only[δ];exact ms2_0 z (by ring))
   have g:=i 1;have V:=i (-1)
   have c4:R.coeff 1=0:=ms2_8 (by linear_combination V-g:2*R.coeff 1=0) ms2_2
   have c5:S.coeff 1=0:=ms2_8 (by linear_combination V+g:2*S.coeff 1=0) ms2_2;have l:=W 1 0;have
     m:=W 0 1
   rw[ms2_h,ms2_x,ms2_x,ms2_d a 0,c4,c5,b] at l m
   exact ms2_e6 (c:=D*P.coeff 1) I b1 E (ms2_0 l (by ring)) (ms2_0 m (by ring)) fA (gh ⟨rfl,
    H▸Nat.succ_pos 3⟩) J
private lemma ms2_9b {p q : ℂ} {P Q R S : lg} {O aH o Z : lj} (G : p ≠ 0) (s : q ≠ 0)
 (H : ms2_U P = 3) (n : ms2_U R = 3 \/ ms2_U R = 2) (mJ : ms2_m P Q R S) (M : ¬ ol O aH)
 (nZ : ¬ ol o Z) (hO : ¬ ol O o) (W : ¬ ol O Z) (fA : ms2_mv (1, 0) P Q R S O aH o Z = 0)
 (Y : ms2_J p q P Q R S O aH o Z) (hQ : ms2_Q p q P Q R S O aH o Z) : False:=by
 obtain⟨v,N,_,J,_⟩:=Y;obtain⟨V,L,h,b,g,f⟩:=mJ;have a:ms2_U Q=1:=ms2_X (H▸V);rcases n with
  n|n
 · have r:ms2_U S=1:=ms2_X (n▸L);have m:=ms2_bw s a.le n r g f hO nZ J
   have I:=ms2_bw G r.le H a h b (hO ∘ ms2_u) M fun x y=>(eH _ _).trans (J x y)
   rw[ms2_h,ms2_g,ms2_g,sum_range_one,sum_range_one,I,m,ms2_b,ms2_a,ms2_a,ms2_b,ev,ms2_b,ms2_a,
    ms2_a,ms2_b] at v;exact jB (ms2_n 27) ms2_2 v.symm
 · have r:ms2_U S=2:=ms2_X (n▸L)
   let w:=o.1*O.2-o.2*O.1;let B:=Z.1*O.2-Z.2*O.1;let E:=Z.1*o.2-Z.2*o.1
   let a1:=aH.1*O.2-aH.2*O.1;let a2:=aH.1*o.2-aH.2*o.1
   have D:w≠0:=ms2_c hO;have K:B≠0:=ms2_c W;have T:E≠0:=ms2_c nZ
   have F:=ms2_A (q*w*B*(R.coeff 1*B+S.coeff 1*w)) (q*w*E*(2*R.coeff 1*B+S.coeff 1*w))
    (p*w^2*P.coeff 2*a1+q*w*R.coeff 1*E^2) (p*w^2*(-Q.coeff 0*w+P.coeff 2*a2)) 0 fun t=>by
     have A (u:lj) c d (p:u.1*O.2-u.2*O.1=c) (q:u.1*o.2-u.2*o.1=d):
      u.1*(O.2+t*o.2)+u.2*(-O.1-t*o.1)=c+d*t:=by rw[<-p,<-q];ring
     have z:=J (O.2+t*o.2) (-O.1-t*o.1);rw[ms2_h,ms2_i,ms2_i,ms2_d a 0,ms2_d a 1,ms2_d n 0,
      ms2_d r 0,(H▸h:P.coeff 3=1),(a▸b:Q.coeff 1=1),(n▸g:R.coeff 2=1),(r▸f:S.coeff 2=1),
      A O 0 (-w) (by rw[eG,sub_self]) (by rw[neg_sub,eG o.2,eG o.1]),A aH a1 a2 rfl rfl,
      A o w 0 rfl (by rw[eG,sub_self]),A Z B E rfl rfl] at z
     clear_value w B E a1 a2;exact ms2_0 z (by ring)
   clear_value w B E;have d:=ms2_8 F.1 (gq (gq s D) K);have k:=ms2_8 F.2.1 (gq (gq s D) T)
   have e:R.coeff 1=0:=ms2_N (by linear_combination k-d:R.coeff 1*B=0) K
   have U:S.coeff 1=0:=ms2_N (by rw[e,ms2_a,ev] at d;exact d) D
   have l:P.coeff 2=0:=ms2_8 (ms2_N (by have z:=F.2.2.1;rwa[e,ms2_b,ms2_a,eu] at z) (ms2_c
    M)) (gq G (gr 2 D))
   have I:Q.coeff 0=0:=neg_eq_zero.mp (ms2_8 (ms2_N (by
    have z:=F.2.2.2.1;rwa[l,ms2_a,eu,<-eF] at z) D) (gq G (gr 2 D)))
   have i:=N 1 0;have j:=N 0 1;rw[ms2_h,ms2_x,ms2_x,I,e,U,(a▸b:Q.coeff 1=1)] at i j
   exact ms2_e6 (c:=p*P.coeff 0) s n r (ms2_0 i (by ring)) (ms2_0 j (by ring)) fA (gi ⟨rfl,a.ge⟩) hQ
private lemma ms2_o9 {N T : ℂ} {P Q R S : lg} {O aH o Z : lj} (uD : N ≠ 0) (uB : T ≠ 0) (rH : 2
 ≤
 (ms2_U R)) (n : ms2_U R ≤ ms2_U P) (mJ : ms2_m P Q R S) (A : O ≠ (0, 0)) (nA : ¬ ol O aH)
 (nZ : ¬ ol o Z) (t : ∀ w ∈ ({(1, 0), (0, 1), (3, -2)} : Finset lj), min (ms2_v w P Q O
 aH) (ms2_v w R S o Z) = 0) (F : ∀ x y, N * P.eval (O.1 * x + O.2 * y) * Q.eval (aH.1 * x + aH.2 *
  y) +
 T * R.eval (o.1 * x + o.2 * y) * S.eval (Z.1 * x + Z.2 * y) = ms2_q x y) : False:=by
 have hj:=ms2_P mJ.1 mJ.2.1 F;have hQ:ms2_Q N T P Q R S O aH o Z:=fun x y=>by
  obtain⟨_,_,p,q,r,s⟩:=mJ;have z:=hj.2.2.2.2 x y;rwa[p,q,r,s,eo,eo,eo,eo] at z
 have fA:=t _ (fg.mpr (gh rfl));have fB:=t _ (fg.mpr (gi (fg.mpr (gh rfl))))
 have f:=t _ (fg.mpr (gi (fg.mpr (gi (fh.mpr rfl)))))
 have K (u v:lj) (hu:u≠(0,0)) (ha:(u=O/\1≤ms2_U P)\/(u=aH/\1≤ms2_U Q)) (hb:(v=o/\1≤ms2_U
  R)\/(v=Z/\1≤ms2_U S)):¬ol u v:=fun hp=>by
  have z0 {x y:lj} {p q:ℕ} (g:(ol u x/\1≤p)\/(ol u y/\1≤q)):
   (x.1*u.2+x.2*-u.1)^p*(y.1*u.2+y.2*-u.1)^q=0:=g.elim
   (fun⟨e,d⟩=>by rw[mul_neg,ms2_u e,add_neg_cancel,zero_pow (iG d),ms2_a])
   fun⟨e,d⟩=>by rw[mul_neg y.2,ms2_u e,add_neg_cancel,zero_pow (iG d),ms2_b]
  have j:=z0 (x:=O) (y:=aH) (ha.imp (fun⟨e,d⟩=>⟨e▸eG u.1 u.2,d⟩) fun⟨e,d⟩=>⟨e▸eG u.1 u.2,d⟩)
  have k:=z0 (hb.imp (fun⟨e,d⟩=>⟨e▸hp,d⟩) fun⟨e,d⟩=>⟨e▸hp,d⟩)
  have W:=hQ u.2 (-u.1);rw[eF N,j,ms2_b,eF T,k,ms2_b,eu] at W
  have M (w:lj) (hw:ol w u) (h0':ms2_mv w P Q R S O aH o Z=0) : False:=by
   have g:=ms2_o8 hu hw hp;have m:1≤ms2_mv w P Q R S O aH o Z:=le_min (ms2_p (ha.imp (fun⟨e,
    d⟩=>⟨e▸hw,d⟩) fun⟨e,d⟩=>⟨e▸hw,d⟩))
    (ms2_p (hb.imp (fun⟨e,d⟩=>⟨e▸g,d⟩) fun⟨e,d⟩=>⟨e▸g,d⟩));exact ms2_n0 m h0'
  rcases gR W.symm with aH'|aH'
  · exact(gR aH').elim (fun x=>M (1,0) (ms2_lx x) fA) fun y=>M (0,1) (ms2_ly (neg_eq_zero.mp (gs
     y))) fB
  · exact M (3,-2) (gS (by rw[mul_neg,sub_neg_eq_add] at aH';rwa[ms2_R,sub_neg_eq_add])) f
 have bp:=mJ.1;have bo:=mJ.2.1;have Y:=gA one_le_two rH;have E:=Y.trans n
 have hO:=K O o A (gh ⟨rfl,E⟩) (gh ⟨rfl,Y⟩)
 rcases (show ms2_U P=4\/ms2_U P=3\/ms2_U P=2 by clear*- bp rH n;omega) with H|H|H
 · exact ms2_9a uD uB H rH mJ nZ hO fA fB hj hQ
 · have I:ms2_U R=3\/ms2_U R=2:=by clear*- H rH n;omega
   exact ms2_9b uD uB H I mJ nA nZ hO (K O Z A (gh ⟨rfl,E⟩) (gi ⟨rfl,by clear*- bo I;omega⟩))
    fA hj hQ
 · have c:aH≠(0,0):=fun z=>nA (by rw[ol,z,ms2_b,ms2_b])
   have I:=le_antisymm (n.trans_eq H) rH;have q:1≤ms2_U Q:=(ms2_X (H▸bp):ms2_U Q=2)▸one_le_two
   have s:1≤ms2_U S:=(ms2_X (I▸bo):ms2_U S=2)▸one_le_two
   have oZ:=K O Z A (gh ⟨rfl,E⟩) (gi ⟨rfl,s⟩);have aO:=K aH o c (gi ⟨rfl,q⟩) (gh ⟨rfl,Y⟩)
   have aZ:=K aH Z c (gi ⟨rfl,q⟩) (gi ⟨rfl,s⟩);clear*- uD uB H I mJ nA nZ hO oZ aO aZ hj
   obtain⟨_,W,_,Y,_⟩:=hj;obtain⟨J,K,h,f,g,d⟩:=mJ;have m:ms2_U Q=2:=ms2_X (H▸J);have k:ms2_U
    S=2:=ms2_X (I▸K)
   have a x y:=let p:=O.1*x+O.2*y;let q:=aH.1*x+aH.2*y;let r:=o.1*x+o.2*y;let s:=Z.1*x+Z.2*y
    show N*p*q*(P.coeff 1*q+Q.coeff 1*p)+T*r*s*(R.coeff 1*s+S.coeff 1*r)=0 by
     have z:=Y x y;rw[ms2_h,ms2_i,ms2_i] at z
     change N*(_*q^3+_*p*q^2+_*p^2*q+_*p^3)+T*(_*s^3+_*r*s^2+_*r^2*s+_*r^3)=0 at z
     rw[ms2_d H 0,ms2_d m 0,ms2_d I 0,ms2_d k 0,(H▸h:P.coeff 2=1),(m▸f:Q.coeff 2=1),
      (I▸g:R.coeff 2=1),(k▸d:S.coeff 2=1)] at z;clear_value p q r s;exact ms2_0 z (by ring)
   have G (e c1 c2:ℂ) (A B U V:lj) (hd:e≠0) (hA:¬ol A B) (hB:¬ol U V) (p11:¬ol A U) (p12:¬ol A V)
    (p21:¬ol B U) (p22:¬ol B V)
    (e1:e*(U.1*A.2-U.2*A.1)*(V.1*A.2-V.2*A.1)*(c1*(V.1*A.2-V.2*A.1)+c2*(U.1*A.2-U.2*A.1))=0)
    (e2:e*(U.1*B.2-U.2*B.1)*(V.1*B.2-V.2*B.1)*(c1*(V.1*B.2-V.2*B.1)+c2*(U.1*B.2-U.2*B.1))=0) :
    c1=0/\c2=0:=by
    have c:=ms2_8 e1 (gq (gq hd (ms2_c p11)) (ms2_c p12))
    have b:=ms2_8 e2 (gq (gq hd (ms2_c p21)) (ms2_c p22))
    have w:(U.1*A.2-U.2*A.1)*(V.1*B.2-V.2*B.1)-(V.1*A.2-V.2*A.1)*(U.1*B.2-U.2*B.1)≠0:=fun h=>
     gq (ms2_c hB) (ms2_c hA) (by linear_combination h)
    generalize U.1*A.2-U.2*A.1=p,V.1*A.2-V.2*A.1=q,U.1*B.2-U.2*B.1=r,V.1*B.2-V.2*B.1=s at c b w
    exact⟨ms2_N (by linear_combination p*b-r*c:c1*(p*s-q*r)=0) w,
     ms2_N (by linear_combination s*c-q*b:c2*(p*s-q*r)=0) w⟩
   have D (nZ H:lj):nZ.1*H.2+nZ.2*-H.1=nZ.1*H.2-nZ.2*H.1:=by rw[mul_neg,ms2_a3]
   have cz (nZ:lj):nZ.1*nZ.2-nZ.2*nZ.1=0:=by rw[eG nZ.2,sub_self]
   obtain⟨l,L⟩:=G T (R.coeff 1) (S.coeff 1) O aH o Z uB nA nZ hO oZ aO aZ
    (by have z:=a O.2 (-O.1);rwa[D,D,D,D,cz,ms2_b,ms2_a,ms2_a,ev] at z)
    (by have z:=a aH.2 (-aH.1);rwa[D,D,D,D,cz,ms2_b,ms2_a,ev] at z)
   obtain⟨i,j⟩:=G N (P.coeff 1) (Q.coeff 1) o Z O aH uD nZ nA (hO ∘ ms2_u) (aO ∘ ms2_u) (oZ ∘
    ms2_u) (aZ ∘ ms2_u) (by have z:=a o.2 (-o.1);rwa[D,D,D,D,cz,ms2_b,ms2_a,ms2_a,eu] at z)
    (by have z:=a Z.2 (-Z.1);rwa[D,D,D,D,cz,ms2_b,ms2_a,eu] at z)
   have z:=W 1 0;rw[ms2_h,ms2_x,ms2_x,i,j,l,L,ms2_b,ms2_a,ms2_a,ms2_b,ms2_a,eu,ms2_b,ms2_a,ms2_a,
    eu,ms2_b,ms2_b,eu,ev,ms2_a,ms2_b,eo] at z;exact ms2_Z z.symm
private lemma ms2_mr {A B : lg} (a : ms2_O A ≠ 0) (b : ms2_O B ≠ 0) : ∃(c:ℂ) (F G:lg),c≠0/\ms2_U
 F=ms2_U A/\ms2_U G=ms2_U B/\ms2_O F=1/\ ms2_O G=1/\∀x y,A.eval x*B.eval y=c*F.eval x*G.eval y:=
 ⟨_,C (ms2_O A)⁻¹*A,C (ms2_O B)⁻¹*B,gq a b,gl (gW a),gl (gW b),by unfold ms2_O;rw[c4,c5,kW a],by
  unfold ms2_O;rw[c4,c5,kW b],fun _ _=>by rw[cx,cx,ms2_1,ms2_1];rw[eF (ms2_O A*_),
    mul_mul_mul_comm,<-eF
   (ms2_O A),jD a,en,<-eF (ms2_O B),jD b,en]⟩
private lemma ms2_aj {w : lj} (o : w ≠ (0, 0)) {P Q : lg} {U V : lj} (j : P ≠ 0) (k : Q ≠ 0) (p : U
 ≠ (0, 0)) (l : V ≠ (0, 0)) (q : ¬ ol U V) (m : ms2_U P + ms2_U Q = 4) (r : 1 ≤ ms2_v w P Q
 U V) : ∃(c:ℂ) (A B:lg) (W:lj),c≠0/\ms2_U A=ms2_v w P Q U V/\ms2_U A+ms2_U B=4/\
 ms2_O A=1/\ms2_O B=1/\¬ol w W/\ ((ms2_r U/\ms2_r V)->W.1.im=0/\W.2.im=0)/\ ∀x
 y,P.eval (U.1*x+U.2*y)*Q.eval (V.1*x+V.2*y)=c*A.eval (w.1*x+w.2*y)*B.eval (W.1 * x+W.2*y):=by
 have d (A B:lg) (u v:lj) (hA:A≠0) (hB:B≠0) (hu:u≠(0,0)) (f:ol w u) (hd:ms2_U A+ms2_U B=4):∃(c:ℂ)
  (F G:lg),c≠0/\ms2_U F=ms2_U A/\ms2_U F+ms2_U G=4/\ms2_O F=1/\ ms2_O G=1/\∀x y,A.eval
   (u.1*x+u.2*y)*B.eval (v.1*x+v.2*y)= c*F.eval (w.1*x+w.2*y)*G.eval (v.1*x+v.2*y):=by
  obtain⟨s,a,i⟩:=(om o hu).mp f;let R:=A.comp (C s*X);have e:(C s*X).natDegree=1:=by rw[gl a,aE]
  have b:R.natDegree=A.natDegree:=by rw[eP,e,eo]
  have g:ms2_O R≠0:=by
   unfold ms2_O;rw[jp (e▸one_ne_zero),c4,c5,leadingCoeff_X,eo];exact gq (gm hA) (gr _ a)
  obtain⟨c,F,G,K,t,H,D,z,E⟩:=ms2_mr g (gm hB)
  exact⟨c,F,G,K,t.trans b,by unfold ms2_U at t H hd ⊢;rw[t,b,H,hd],D,z,fun x y=>by
   rw[i,<-E,ms2_cx,eF s,eF s,<-eI]⟩
 by_cases f:ol w U
 · have n:¬ol w V:=fun h=>q (ms2_o8 o (ms2_u f) h)
   obtain⟨c,A,B,J,t,H,D,z,E⟩:=d P Q U V j k p f m
   exact⟨c,A,B,V,J,by rw[ms2_v,if_pos f,if_neg n,eu,t],H,D,z,n,And.right,E⟩
 · have n:ol w V:=by by_contra n;rw[ms2_v,if_neg f,if_neg n] at r;exact ms2_n0 r rfl
   obtain⟨c,A,B,J,t,H,D,z,E⟩:=d Q P V U k j l n (by omega)
   exact⟨c,A,B,U,J,by rw[ms2_v,if_neg f,if_pos n,ev,t],H,D,z,f,And.left,fun x y=>(eG _
    _).trans (E x y)⟩
private lemma ms2_aJ {P Q : lg} {U V : lj} (e : P ≠ 0) (f : Q ≠ 0) (k : U ≠ (0, 0)) (g : V ≠ (0, 0))
 (j : ¬ ol U V) (h : ms2_U P + ms2_U Q = 4) : ∃(c:ℂ) (A B:lg) (u
 v:lj),c≠0/\2≤ms2_U A/\ms2_U A+ms2_U B=4/\ms2_O A=1/\
 ms2_O B=1/\u≠(0,0)/\¬ol u v/\(∀w,ms2_v w A B u v=ms2_v w P Q U V)/\ ∀x y,P.eval
 (U.1*x+U.2*y)*Q.eval (V.1*x+V.2*y)=c*A.eval (u.1*x+u.2*y)*B.eval (v.1*x+v.2 *y):=by
 by_cases i:2≤ms2_U P
 · obtain⟨c,A,B,n,a,b,l,d,m⟩:=ms2_mr (gm e) (gm f)
   exact⟨c,A,B,U,V,n,a.symm▸i,by rw[a,b,h],l,d,k,j,fun w=>by rw[ms2_v,ms2_v,a,b],fun x y=>m _ _⟩
 · obtain⟨c,A,B,n,a,b,l,d,m⟩:=ms2_mr (gm f) (gm e)
   exact⟨c,A,B,V,U,n,by omega,by omega,l,d,g,j ∘ ms2_u,fun w=>by rw[ms2_v,ms2_v,a,b,eH],fun x
    y=>(eG _ _).trans (m _ _)⟩
private lemma pd (f : lm → lm → lg) (α β : lm → lm → ℂ) (bK : ∀ a b : ℕ, b < a → 0 < b →
  (Nat.card (mE ![a, b] 2) : ℂ) =
   Matrix.det fun i j : lm => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) :
 ∃r₁ r₂:ℂ,r₁+r₂= -3 /\4*(r₁*r₂)^3-117*(r₁*r₂)^2+783*(r₁*r₂)-1458=0 /\
  ((∀i j,(α i j).im=0/\(β i j).im=0)->r₁.im=0/\r₂.im=0):=by
 have hP:n8 2=(f 0 0).aeval (fT (α 0 0)*fW 0+fT (β 0 0)*fW 1)* (f 1 1).aeval (fT (α 1 1)*fW 0+fT (β
  1 1)*fW 1)+(-f 0 1).aeval (fT (α 0 1)*fW 0+fT (β 0 1)*fW 1)*
  (f 1 0).aeval (fT (α 1 0)*fW 0+fT (β 1 0)*fW 1):=gu<|nN _ 1 1 fun a b hb ha=>by
  rw[ms2_6,ms2_e,oa 2 a b ha hb,bK a b ha hb,ms2_dt,ms2_7,eval_neg,ms2_R,<-ms2_a3]
 obtain⟨bn,bk,O,a4,G,aD,F,ck,H⟩:=oz (f 0 0) (f 1 1) (α 0 0,β 0 0) (α 1 1,β 1 1) (gi trivial)
 obtain⟨bl,bj,a3,Z,aB,aA,aU,cj,J⟩:=oz (-f 0 1) (f 1 0) (α 0 1,β 0 1) (α 1 0,β 1 0) (gi trivial)
 dsimp only at H J ck cj;rw[H,J] at hP
 have a0 (r:∀i j,(α i j).im=0/\(β i j).im=0):(ms2_r O/\ms2_r a4)/\(ms2_r a3/\ms2_r Z):=
  let ⟨p,q,s,t⟩:=ck ⟨(r 0 0).1,(r 0 0).2,(r 1 1).1,(r 1 1).2⟩
  let ⟨u,v,w,z⟩:=cj ⟨(r 0 1).1,(r 0 1).2,(r 1 0).1,(r 1 0).2⟩;⟨⟨⟨p,q⟩,⟨s,t⟩⟩,⟨⟨u,v⟩,⟨w,z⟩⟩⟩
 obtain⟨bv,bt,bu,br,m,l⟩:=oC 2 (ip 2) bn bk bl bj O a4 a3 Z G aD F aB aA aU hP
 let k c (P:lg) (w:lj):=C c*P.comp (X+C (-w.1-3/2*w.2))
 have sk {c:ℂ} (hc:c≠0) {P:lg} (h:P≠0) (w:lj):k c P w≠0/\(k c P w).natDegree=ms2_U P:=⟨gq
  (C_ne_zero.mpr hc) fun e=>gm h (by
   have z:=gH leadingCoeff e
   rwa[jp (by rw[jU];exact one_ne_zero),(iE _).leadingCoeff,ms2_4,eo,leadingCoeff_zero] at z),
   by rw[gl hc,eP,eQ,eo]⟩
 have n:=ms2_n 12;let a8:=k 12 bn O;let a6:=k 1 bk a4;let a7:=k 12 bl a3;let a5:=k 1 bj Z
 obtain⟨b5:a8≠0,d8⟩:=sk n bv O;obtain⟨Q:a6≠0,d6⟩:=sk ms2_j bt a4
 obtain⟨b4:a7≠0,d7⟩:=sk n bu a3;obtain⟨R:a5≠0,q9⟩:=sk ms2_j br Z;have B:ms2_U a8+ms2_U a6=4:=by
  unfold ms2_U;rw[d8,d6,m]
 have D:ms2_U a7+ms2_U a5=4:=by unfold ms2_U;rw[d7,q9,l]
 have aI x y:a8.eval (O.1*x+O.2*y)*a6.eval (a4.1*x+a4.2*y)+a7.eval (a3.1*x+a3.2*y)*a5.eval
  (Z.1*x+Z.2*y)=ms2_q x y:=by
  have lw (w:lj):w.1*x+w.2*y+(-w.1-3/2*w.2)=w.1*(x-1)+w.2*(y-3/2):=by ring
  have K:=ms2_e9 x y;rw[hP,ms2_7,eI,<-eF,<-eF] at K
  rwa[ms2_ce,ms2_ce,ms2_ce,ms2_ce,en,en,lw,lw,lw,lw]
 clear_value a8 a6 a7 a5;clear H J ck cj hP sk bv bt bu br m l d8 d6 d7 q9 bK
 have cE:=(ms2_P (d:=1) (e:=1) B D fun x y=>by rw[en,en];exact aI x y).2.2.2.2
 have E:=oo 2 (ip 2) (ms2_O a8*ms2_O a6) (ms2_O a7*ms2_O a5) (gq (gm b5) (gm Q)) (gq (gm b4) (gm
  R)) O a4 a3 Z G aD aB aA (ms2_U a8) (ms2_U a6)
  (ms2_U a7) (ms2_U a5) B D F aU fun x y=>by
   have z:=cE x y;rw[en,en] at z;rw[ms2_9,dX,show ((2+1:ℕ):ℂ)=3 by norm_cast];exact z
 set gx:=ms2_mv (1,0) a8 a6 a7 a5 O a4 a3 Z with c7
 set gy:=ms2_mv (0,1) a8 a6 a7 a5 O a4 a3 Z with bc
 set gz:=ms2_mv (3,-2) a8 a6 a7 a5 O a4 a3 Z with c3
 have cu:gx≤1:=E.1.symm.trans_le (hI _ _);have ct:gy≤2:=E.2.1.symm.trans_le (hI _ _)
 have cr:gz≤1:=E.2.2.1.symm.trans_le (hI _ _);clear E cE
 have A (w:lj) (hw:w≠(0,0)) (g:ℕ) (hg:1≤g) (M:ms2_mv w a8 a6 a7 a5 O a4 a3 Z=g):∃(J K:ℂ) (L C D
  E:lg) (u v:lj),J≠0/\K≠0/\ms2_U L=g/\g≤ms2_U D/\ms2_m L C D E/\ ¬ol w u/\¬ol w v/\((∀i j,ms2_r (α i
   j,β i j))->ms2_r u/\ms2_r v)/\
   ∀x y,J*L.eval (w.1*x+w.2*y)*C.eval (u.1*x+u.2*y)+K*D.eval (w.1*x+w.2*y)*E.eval
    (v.1*x+v.2*y)=ms2_q x y:=by
  obtain⟨J,L,C,u,i,d1,N,e,m1,n1,a,p⟩:=ms2_aj hw b5 Q G aD F B (le_min_iff.mp (M▸hg)).1
  obtain⟨K,D,E,v,c,I,b,d,m2,q,S,j⟩:=ms2_aj hw b4 R aB aA aU D (le_min_iff.mp (M▸hg)).2
  dsimp only[ms2_mv] at M;rw[<-d1,<-I] at M;rcases min_choice (ms2_U L) (ms2_U D) with h|h
  · exact⟨J,K,L,C,D,E,u,v,i,c,h.symm.trans M,M▸h▸min_le_right _ _,⟨N,b,e,m1,d,m2⟩,n1,q,fun z=>⟨a
    (a0 z).1,S
   (a0 z).2⟩,fun x y=>by rw[<-p,<-j];exact aI x y⟩
  · exact⟨K,J,D,E,L,C,v,u,c,i,h.symm.trans M,M▸h▸hI _ _,⟨b,N,d,m2,e,m1⟩,q,n1,fun z=>⟨S (a0 z).2,a
   (a0 z).1⟩,fun x y=>by rw[eH,<-p,<-j];exact aI x y⟩
 by_cases bd:1≤gx
 · obtain⟨c1,c2,L,al,o,ak,u,v,r1,r2,d1,I,hm,n1,n2,_,ht⟩:=A (1,0) (ms2_j ∘ gH Prod.fst)
    1 (ip 1)
    (c7.symm.trans (Nat.le_antisymm cu bd))
   exact gZ (ms2_o2 (ms2_l 2) ms2_T ms2_Z (fun x _=> -6*x) (fun x y=>
    -3/4*x^2+25/2*x*y+-6*y^2) (fun t x _=>by rw[<-eF,eG (-6),eF])
    (ms2_h2 (-3/4) (25/2) (-6)) (fun _=>by rw[ms2_b,sq,ms2_a,ms2_b,ms2_b,ev,ev])
    (gi ⟨rfl,rfl,rfl,rfl,by rw[ms2_4,eo,ms2_b,sq,ms2_a,ms2_b,eu,eu],by norm_num⟩)
    r1 r2 d1 I hm (fun h=>n1 (ms2_lx h)) (fun h=>n2 (ms2_lx h))
    (fun x y=>by have z:=ht x y;rw[ms2_q,en,ms2_a,eu] at z;exact ms2_0 z (by ring))
    fun h1 h2=>ms2_o0 (h:=(1,0)) ms2_j c1 c2 u.2 v.2 L al o ak fun x y=>by
     have z:=ht x y;rwa[h1,h2,ms2_a x,ev,ev] at z)
 · by_cases bb:1≤gz
   · obtain⟨c1,c2,L,al,o,ak,u,v,r1,r2,d1,I,hm,n1,n2,_,ht⟩:=A (3,-2) (ms2_T ∘ gH Prod.fst) 1 (ip 1)
      (c3.symm.trans (Nat.le_antisymm cr bb))
     let M:=(u.1/3,(2*u.1+3*u.2)/3);let N:=(v.1/3,(2*v.1+3*v.2)/3)
     have lw (w:lj) z y:w.1*((z+2*y)/3)+w.2*y=w.1/3*z+(2*w.1+3*w.2)/3*y:=by ring
     have bT z y:c1*L.eval z*al.eval (M.1*z+M.2*y)+c2*o.eval z*ak.eval (N.1*z+N.2*y)=
      z*y^2*(1/3*z+2/3*y)+(-1/12*z^2+23/6*z*y+2*y^2)+(-2*z+-4*y)+27/2:=by
      have q:=ht ((z+2*y)/3) y;dsimp only[ms2_q,M,N] at q ⊢
      rw[show (3:ℂ)*((z+2*y)/3)+-2*y=z by rw[j0 _ ms2_T,ms2_R,<-ms2_a3,add_sub_cancel_right],
       lw u,lw
       v] at q;exact ms2_0 q (by ring)
     have h0 (h1:M.1=0) (h2:N.1=0):=ms2_o0 (h:=(3,-2)) ms2_T c1 c2 M.2 N.2 L al o ak fun x y=>by
      have e (w:lj) (g:w.1/3=0):w.1*x+w.2*y=(2*w.1+3*w.2)/3*y:=by
       rw[af (div_eq_zero_iff.mp g) ms2_T,ms2_a,ms2_b,ev,ev,
        mul_div_cancel_left₀ _ ms2_T]
      have q:=ht x y;rwa[e u h1,e v h2] at q
     exact gZ (ms2_o2 (jB ms2_2 ms2_T) (one_div_ne_zero ms2_T) ms2_2 (fun z y=> -2*z+-4*y)
      (fun z y=> -1/12*z^2+23/6*z*y+2*y^2) (fun t x y=>by rw[eI,<-eF,<-eF,eG (-2),eG (-4),eF,eF])
      (ms2_h2 (-1/12) (23/6) 2) (fun _=>by rw[ms2_b,sq,ms2_a,ms2_b,ms2_b,ev,ev,ms2_a,ev])
      (gh (ms2_l 4)) r1 r2 d1 I hm (fun h=>n1 (by rw[ol];linear_combination 3*h))
      (fun h=>n2 (by rw[ol];linear_combination 3*h)) bT h0)
   · rcases (show gy=2\/gy=1\/gy=0 by clear*- ct;omega) with aX|aX|aX
     · obtain⟨c1,c2,L,al,o,ak,u,v,r1,r2,d1,I,hm,n1,n2,hr,ht⟩:=A (0,
      1) (ms2_j ∘ gH Prod.snd) 2 one_le_two
        (bc.symm.trans aX)
       obtain⟨x,y,⟨p,q⟩,w⟩:=ms2_o5 r1 r2 d1 I hm (fun h=>n1 (ms2_ly h)) (fun h=>n2 (ms2_ly h)) hr
        fun x y=>by have z:=ht x y;rwa[ms2_a,en,ev] at z
       exact⟨x,y,p,q,w⟩
     · obtain⟨c1,c2,L,al,o,ak,u,v,r1,r2,d1,I,hm,n1,n2,_,ht⟩:=A (0,1) (ms2_j ∘ gH Prod.snd) 1 (ip 1)
        (bc.symm.trans aX)
       exact gZ (ms2_o6 r1 r2 d1 I hm (fun h=>n1 (ms2_ly h)) (fun h=>n2 (ms2_ly h)) fun x y=>by
        have z:=ht x y;rwa[ms2_a,en,ev] at z)
     · obtain⟨c1,L,al,bp,u,r1,t1,d1,V,m1,f1,T,o1,Y⟩:=ms2_aJ b5 Q G aD F B
       obtain⟨c2,o,ak,bo,v,r2,t2,I,U,m2,f2,S,o2,W⟩:=ms2_aJ b4 R aB aA aU D
       have c0:∀w∈({(1,0),(0,1),(3,-2)} : Finset lj),ms2_mv w L al o ak bp u bo v=0:=by
        intro w hw;dsimp only[ms2_mv];rw[o1,o2];simp only[fg,fh] at hw;rcases hw with rfl|rfl|rfl
        · exact c7.symm.trans (Nat.eq_zero_of_not_pos bd)
        · exact bc.symm.trans aX
        · exact c3.symm.trans (Nat.eq_zero_of_not_pos bb)
       exact gZ ((le_total (ms2_U o) (ms2_U L)).elim (fun h=>ms2_o9 r1 r2 t2 h ⟨d1,I,V,m1,U,m2⟩ f1
        T S c0 fun x y=>by rw[<-Y,<-W];exact aI x y)
        (fun h=>ms2_o9 r2 r1 t1 h ⟨I,d1,U,m2,V,m1⟩ f2 S T (fun w hw=>(min_comm _ _).trans (c0 w
         hw)) fun x y=>by rw[eH,<-Y,<-W];exact aI x y))
private lemma ms2_f0 {m : ℕ} (g : m ≤ 1) : ∃(u v w k:lm->lm->ℤ),(∀i j,0≤k i j)/\∀a b,b < a->0 <
 b->(Nat.card (mE ![a,b] m):ℂ)=det fun i j:lm => (ly (u i j*a+v i j*b+w i j) (k i j):ℂ):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp g with rfl|rfl
 · refine⟨0,!![0,0;1,1],!![0,0;0,1],!![0,0;1,1],fun
   | ⟨0,_⟩,⟨0,_⟩=>ip 0| ⟨0,_⟩,⟨1,_⟩=>ip 0| ⟨1,_⟩,⟨0,_⟩=>zero_le_one
   | ⟨1,_⟩,⟨1,_⟩=>zero_le_one,fun a b _ _=>?_⟩
   have f z:ly z 1=z:=by
    rw[ly,if_neg (Int.not_lt.mpr zero_le_one),show (1:ℤ).toNat=1 from rfl,dK,dL,dW,cs,en,
     Nat.factorial_one,dV,Int.ediv_one]
   rw[mH,dV,ms2_dt];dsimp only[Pi.zero_apply,of_apply,cons_val_zero,cons_val_one,cons_val_fin_one]
   rw[lF,f,f,Int.cast_one,en,en,zero_mul,ev,en,eu,Int.cast_add,Int.cast_one,add_sub_cancel_left]
 · refine⟨!![2,1;2,0],!![-1,-1;-1,0],!![2,1;0,0],!![2,1;1,0],fun
   | ⟨0,_⟩,⟨0,_⟩=>Int.natCast_nonneg 2| ⟨0,_⟩,⟨1,_⟩=>zero_le_one| ⟨1,_⟩,⟨0,_⟩=>zero_le_one
   | ⟨1,_⟩,⟨1,_⟩=>ip 0,fun a b L hb=>?_⟩
   have h:=gH (Int.cast (R:=ℂ)) (nT a b L hb);rw[d5,dr,Int.cast_sub,bP,bP,dZ,dV] at h;rw[h,ms2_dt]
   have l:=L.le.trans (two_mul a▸kK a a)
   have e:ly (2*(a:ℤ)+-1*b+2) 2=((2*a-b+2).choose 2:ℤ):=by
    rw[<-lG,bR,Int.ofNat_sub l,bS,cm,<-sub_eq_add_neg];rfl
   have d:ly (1*(a:ℤ)+-1*b+1) 1=((a-b+1).choose 1:ℤ):=by
    rw[<-lG,bR,Int.ofNat_sub L.le,en,cm,<-sub_eq_add_neg,dV]
   have c:ly (2*(a:ℤ)+-1*b+0) 1=((2*a-b).choose 1:ℤ):=by
    rw[<-lG,Int.ofNat_sub l,bS,cm,<-sub_eq_add_neg,eu];rfl
   dsimp only[of_apply,cons_val_zero,cons_val_one,cons_val_fin_one];rw[e,d,c,lF]
private lemma ms2_e4 {m : ℕ} (e : m ≤ 1) : ∃(c γ:lm->lm->ℂ) (α β:lm->lm->ℝ) (k:lm->lm -> ℕ),∀a b,b
 < a->0 < b->(Nat.card (mE ![a,b] m):ℂ)=det fun i j:lm => c i j*(lM ℂ (k i j)).eval ((α i j:ℂ)*a +
 (β i j:ℂ)*b+γ i j):=by
 obtain⟨u,v,w,k,d,h⟩:=ms2_f0 e
 refine⟨fun _ _=>1,fun i j=>w i j,fun i j=>u i j,fun i j=>v i j,fun i j=>(k i j).toNat,fun a b L
  hb=>(h a b L hb).trans (gH det (funext fun i=>funext fun j=>?_))⟩
 conv_lhs=>rw[<-gP (d i j),<-lO]
 simp only[en,Complex.ofReal_intCast,Int.cast_add,bP,d5]
private lemma ms2_r9 {m : ℕ} {c α o L : lm -> lm -> ℂ} {k : lm -> lm -> ℕ}
 (h : ∀ a b, b < a -> 0 < b -> (Nat.card (mE ![a, b] m) : ℂ) =
  det fun i j => c i j * (lM ℂ (k i j)).eval (α i j * a + o i j * b + L i j)) (a b : ℕ) (p : b < a)
 (q : 0 < b) : (Nat.card (mE ![a,b] m):ℂ)=
 det fun i j=>(C (c i j)*(lM ℂ (k i j)).comp (X+C (L i j))).eval (α i j*a+o i j*b):=
 (h a b p q).trans (gH det (funext fun _=>funext fun _=>(ms2_ce _ _ _ _).symm))
private lemma pg (m : ℕ) :
 ((∃(f:lm->lm->lg) (α o:lm->lm->ℂ),∀a b:ℕ,b < a->0 < b->(Nat.card (mE ![a,b] m):ℂ) =
   Matrix.det fun i j:lm=>(f i j).eval (α i j*a+o i j*b))↔m≤2) /\
 ((∃(c α o L:lm->lm->ℂ) (k:lm->lm->ℕ),∀a b:ℕ,b < a->0 < b->(Nat.card (mE ![a,b] m):ℂ) =
   Matrix.det fun i j:lm =>c i j*(lM ℂ (k i j)).eval (α i j*a+o i j*b+L i j))↔m≤2):=by
 have O (hm:m≤2):∃(c α o L:lm->lm->ℂ) (k:lm->lm->ℕ),∀a b,b<a->0<b->(Nat.card (mE ![a,b] m):ℂ)=
  det fun i j=>c i j*(lM ℂ (k i j)).eval (α i j*a+o i j*b+L i j):=by
  by_cases e:m≤1
  · obtain⟨c,L,α,o,k,l⟩:=ms2_e4 e;exact⟨c,fun i j=>α i j,fun i j=>o i j,L,k,l⟩
  · exact le_antisymm hm (not_le.mp e)▸oQ
 exact⟨⟨fun⟨f,α,o,h⟩=>not_lt.mp fun g=>oJ g f α o h,fun hm=>let ⟨_,α,o,_,_,h⟩:=O hm;⟨_,α,o,
  ms2_r9 h⟩⟩,⟨fun⟨_,_,_,_,_,h⟩=>not_lt.mp fun g=>oJ g _ _ _ (ms2_r9 h),O⟩⟩
private lemma ph (m : ℕ) :
 ((∃(f:lm->lm->lg) (α o:lm->lm->ℝ),∀a b:ℕ,b < a->0 < b->(Nat.card (mE ![a,b] m):ℂ) =
   Matrix.det fun i j:lm=>(f i j).eval ((α i j:ℂ)*a+(o i j:ℂ)*b))↔m≤1) /\
 ((∃(c Z:lm->lm->ℂ) (α o:lm->lm->ℝ) (k:lm->lm->ℕ),
  ∀a b:ℕ,b < a->0 < b->(Nat.card (mE ![a,b] m):ℂ) =Matrix.det fun i j:lm =>
    c i j*(lM ℂ (k i j)).eval ((α i j:ℂ)*a+(o i j:ℂ)*b+Z i j)) ↔
  m≤1):=by
 have O {f:lm->lm->lg} {α o:lm->lm->ℝ} (h:∀a b,b<a->0<b->(Nat.card (mE ![a,b] m):ℂ)= det fun i
  j:lm=>(f i j).eval ((α i j:ℂ)*a+(o i j:ℂ)*b)):m≤1:=by
  let A i j:ℂ:=α i j;let B i j:ℂ:=o i j;by_contra g;rcases eq_or_ne m 2 with rfl|ne
  · obtain⟨y,z,d,L,n⟩:=pd f A B h;obtain⟨e,g⟩:=n fun _ _=>⟨q4 _,q4 _⟩
    have c:y.re+z.re= -3:=by
     simpa only[Complex.add_re,Complex.neg_re,Complex.re_ofNat] using gH Complex.re d
    rw[show y=(y.re:ℂ) from kE rfl e,show z=(z.re:ℂ) from kE rfl g] at L
    have l:4*(y.re*z.re)^3-117*(y.re*z.re)^2+783*(y.re*z.re)-1458=0:=by exact_mod_cast L
    have:=oK.2.1 (y.re*z.re) (by have:=sq_nonneg (y.re-z.re);have:=gH (·^2) c;linarith);linarith
  · exact oJ (by omega) f A B h
 exact⟨⟨fun⟨_,_,_,h⟩=>O h,fun m=>let ⟨_,_,α,o,_,h⟩:=ms2_e4 m;⟨_,α,o,ms2_r9 h⟩⟩,
  ⟨fun⟨_,_,α,o,_,h⟩=>O (α:=α) (o:=o) (ms2_r9 h),ms2_e4⟩⟩
private lemma ms2_pj (F : lf) (L O : ℚ) (s : 0 ≤ L) (t : L < O) (B : ℕ) (h : ∀ a b : ℕ, B ≤ b -> L *
 b < a -> a < O * b -> ms2_y ![((2 * a : ℕ) : ℂ), ((2 * b : ℕ) : ℂ)] F = 0) : F=0:=by
 classical
 let e:=MvPolynomial.finSuccEquiv ℂ 1
 suffices he:e F=0 from e.injective (he.trans (map_zero e).symm)
 obtain⟨M,q⟩:=exists_nat_gt (((e F).natDegree+3:ℚ)/(O-L));let K:=max B M
 have Z b (hb:K≤b):(e F).map (ms2_y fun _:Fin 1=>((2*b:ℕ):ℂ))=0:=by
  let P:=(e F).map (ms2_y fun _:Fin 1=>((2*b:ℕ):ℂ));by_contra i
  let o:=Nat.floor (L*b)+1;let S:=(range (ms2_U P+1)).image fun d=>((2*(o+d):ℕ):ℂ)
  have j:S⊆P.roots.toFinset:=fun _ z=>by
   obtain⟨d,r,rfl⟩:=mem_image.mp z
   have l:d≤(e F).natDegree:=gA (Nat.lt_succ_iff.mp (je r)) natDegree_map_le
   have f:L*b<(o:ℚ):=by simpa only[o,bR,dV] using Nat.lt_floor_add_one (L*b)
   have u:=Nat.floor_le (iQ s (hE b));have w:(d:ℚ)≤(e F).natDegree:=Nat.cast_le.mpr l
   have A:=(div_lt_iff₀ (sub_pos.mpr t)).mp (gB q (Nat.cast_le.mpr (gA (gE B M) hb)))
   refine Multiset.mem_toFinset.mpr ((jT i).mpr ?_)
   change P.eval ((2*(o+d):ℕ):ℂ)=0;rw[<-MvPolynomial.eval_eq_eval_mv_eval',show Fin.cons
    ((2*(o+d):ℕ):ℂ) (fun _:Fin 1=>((2*b:ℕ):ℂ))=![((2*(o+d):ℕ):ℂ),(2*b:ℕ)] from funext fun
     | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl]
   exact h (o+d) b (gA (gD B M) hb) (by rw[bR];exact gB f (le_add_of_nonneg_right (hE d))) (by
    dsimp only[o];rw[bR,bR,dV];linarith)
  have D:S.card=ms2_U P+1:=(card_image_of_injective _ fun x y a5=>by
   exact ms2_X (Nat.mul_left_cancel ms2_a5 (Nat.cast_injective a5))).trans (card_range _)
  have m:=gA (jX j) (gA (Multiset.toFinset_card_le _) (card_roots' P));unfold ms2_U at D;omega
 clear_value K;refine Polynomial.ext fun d=>?_;rw[aG];let c:=MvPolynomial.finSuccEquiv ℂ 0
 suffices f:c ((e F).coeff d)=0 from c.injective (f.trans (map_zero c).symm)
 let Q:lg:=(c ((e F).coeff d)).map (ms2_y 0);have n:Q.comp (C 2*X)=0:=nM _ K fun b hb=>by
  rw[ms2_cx,show (2:ℂ)*b=(2*b:ℕ) by rw[bS,dX],<-MvPolynomial.eval_eq_eval_mv_eval',show Fin.cons
   ((2*b:ℕ):ℂ) (0:Fin 0->ℂ)=fun _=>((2*b:ℕ):ℂ) from funext fun| ⟨0,_⟩=>rfl]
  simpa only[coeff_map,aG] using gH (·.coeff d) (Z b hb)
 refine Polynomial.ext fun k=>MvPolynomial.ext _ _ fun v=>?_
 have g:=gH (·.coeff k) n;rw[ms2_e5,aG] at g;have p:=ms2_N g (gr k ms2_2)
 simp only[Q,coeff_map,MvPolynomial.eval_zero] at p
 rwa[aG,Subsingleton.elim v 0,mv_c0,<-MvPolynomial.constantCoeff_eq]
private def ms2_K (u v : ℚ) (M : ℕ) (p q : ℤ) := ∃ B : ℕ, 1 ≤ B /\ ∀ a b : ℕ, B ≤ b -> u * b < a ->
 a < v * b -> (M : ℤ) ≤ p * a + q * b
private lemma ms2_w1 (o L : ℚ) (t : o < L) (M : ℕ) (α β : ℤ) : ∃u v:ℚ,o≤u/\u <
 v/\v≤L/\((α=0/\β=0)\/ms2_K u v M α β\/ms2_K u v M (-α) (-β)):=by
 by_cases d:α=0/\β=0
 · exact⟨o,L,ip _,t,ip _,gh d⟩
 let f (x:ℚ):ℚ:=α*x+β;have w:∃u v:ℚ,o≤u/\u<v/\v≤L/\((0<f u/\0<f v)\/(f u<0/\f v<0)):=by
  by_cases H:α=0
  · have e (x:ℚ):f x=β:=by dsimp only[f];rw[H,Int.cast_zero,zero_mul,ev]
    exact⟨o,L,ip _,t,ip _,(ij (fun h=>d ⟨H,h⟩:β≠0)).elim (fun h=>gi ⟨e o▸Int.cast_lt_zero.mpr h,e
     L▸Int.cast_lt_zero.mpr h⟩)
     fun h=>gh ⟨e o▸Int.cast_pos.mpr h,e L▸Int.cast_pos.mpr h⟩⟩
  · have J:(α:ℚ)≠0:=Int.cast_ne_zero.mpr H;let z:ℚ:=-(β:ℚ)/α
    have O (x:ℚ):f x=α*(x-z):=by dsimp only[f,z];rw[mul_sub,j0 _ J,sub_neg_eq_add]
    clear_value z
    have c (u v:ℚ) (h:(0<u-z/\0<v-z)\/(u-z<0/\v-z<0)):(0<f u/\0<f v)\/(f u<0/\f v<0):=by
     rw[O u,O v];rcases h with ⟨p,q⟩| ⟨p,q⟩<;>rcases ij J with n|n
     · exact gi ⟨mul_neg_of_neg_of_pos n p,mul_neg_of_neg_of_pos n q⟩
     · exact gh ⟨mul_pos n p,mul_pos n q⟩
     · exact gh ⟨mul_pos_of_neg_of_neg n p,mul_pos_of_neg_of_neg n q⟩
     · exact gi ⟨mul_neg_of_pos_of_neg n p,mul_neg_of_pos_of_neg n q⟩
    have mp {a b:ℚ} (h:a<b):a<(a+b)/2/\(a+b)/2<b:=⟨by rwa[lt_div_iff₀ two_pos,mul_two,
     add_lt_add_iff_left],by rwa[div_lt_iff₀ two_pos,mul_two,add_lt_add_iff_right]⟩
    obtain⟨m1,m2⟩:=mp t;by_cases l:z≤(o+L)/2
    · obtain⟨p,q⟩:=mp m2;exact⟨_,L,(m1.trans p).le,q,ip _,c _ _ (gh ⟨sub_pos.mpr (gC l p),
       sub_pos.mpr (gC l m2)⟩)⟩
    · obtain⟨p,q⟩:=mp m1;have r:=not_le.mp l;exact⟨o,_,ip _,p,(q.trans m2).le,c _ _ (gi ⟨sub_neg.mpr
       (m1.trans r),sub_neg.mpr (q.trans r)⟩)⟩
 obtain⟨u,v,D,E,F,G⟩:=w;have g (p q:ℤ) (hp:0<(p:ℚ)*u+q) (hq:0<(p:ℚ)*v+q):ms2_K u v M p q:=by
  let δ:=min ((p:ℚ)*u+q) ((p:ℚ)*v+q);obtain⟨B,k⟩:=exists_nat_gt ((M:ℚ)/δ)
  refine⟨max 1 B,gD _ _,fun a b hb ha hc=>?_⟩
  have y:=(div_lt_iff₀ (lt_min hp hq)).mp (gB k (Nat.cast_le.mpr (gA (gE 1 B) hb)))
  have A:δ*b≤(p:ℚ)*a+(q:ℚ)*b:=by
   have s:=hE (α:=ℚ) b;rcases le_or_gt 0 (p:ℚ) with i|j
   · exact(iC (min_le_left ((p:ℚ)*u+q) _) s).trans (by
      rw[add_mul,eF];exact add_le_add_left (ms2_a1 ha.le i) _)
   · exact(iC (min_le_right _ ((p:ℚ)*v+q)) s).trans (by
      rw[add_mul,eF];exact add_le_add_left (mul_le_mul_of_nonpos_left hc.le j.le) _)
  exact_mod_cast (by rw[eG] at y;rw[Int.cast_add,bP,bP,d5,d5];exact(y.trans_le
   A).le:(M:ℚ)≤((p*a+q*b:ℤ):ℚ))
 have ng {x:ℚ} (hx:f x<0):0<((-α:ℤ):ℚ)*x+(-β:ℤ):=by
  rw[Int.cast_neg,neg_mul,Int.cast_neg,<-neg_add,neg_pos];exact hx
 exact⟨u,v,D,E,F,gi (G.imp (fun⟨n,m⟩=>g α β n m) fun⟨n,m⟩=>g (-α) (-β) (ng n) (ng m))⟩
private lemma ms2_pl (ap ao : ℚ) (hr : ap < ao) (c : ℂ) (ua ub u0 va R v0 : ℤ) : let F (a
 b:ℕ):=c*(ly (ua*(2*a:ℕ)+ub*(2*b:ℕ)+u0) (va*(2*a:ℕ)+R*(2*b:ℕ)+v0):ℂ);∃(r s:ℚ) (B:ℕ),ap≤r/\r <
  s/\s≤ao/\1≤B/\(ms2_B r s B F\/ms2_S r s B F):=by
 intro F
 let M:=u0.natAbs+v0.natAbs+2;have m2:(2:ℤ)≤M:=Int.ofNat_le.mpr (Nat.le_add_left 2 _)
 have m0:-(M:ℤ)+2≤u0/\u0≤(M:ℤ)-2/\ -(M:ℤ)+2≤v0/\v0≤(M:ℤ)-2:=by omega
 clear_value M
 have mb {x u:ℤ} (hu:-(M:ℤ)+2≤u) (hx:(M:ℤ)≤x):2≤2*x+u:=by
  have:=add_le_add (add_le_add ((gA zero_le_two m2).trans hx) hx) hu
  rwa[<-two_mul,ev,add_neg_cancel_left] at this
 have m1 {x:ℤ} (hx:(M:ℤ)≤x):1≤2*x:=gA one_le_two (by
  have:=m2.trans hx;rw[two_mul];exact le_add_of_nonneg_of_le (gA zero_le_two this) this)
 obtain⟨r1,s1,T,Y,u1,hV⟩:=ms2_w1 ap ao hr M va R
 obtain⟨Q,P,y,W,w,hU⟩:=ms2_w1 r1 s1 Y M ua ub;obtain⟨Z,O,l,a5,i,hD⟩:=ms2_w1 Q P W M (ua-va) (ub-R)
 have a1 {u v p q} (d:u≤Z) (e:O≤v) (h:ms2_K u v M p q):ms2_K Z O M p q:=let ⟨B,h1,h2⟩:=h;⟨B,h1,fun
  a
  b hb L o=>h2 a b hb (gC (iC d (hE _)) L) (gB o (iC e (hE _)))⟩
 have mk {B} (hB:1≤B) (h:ms2_B Z O B F\/ms2_S Z O B F):∃r s B,ap≤r/\r<s/\s≤ao/\1≤B/\(ms2_B r s B
  F\/ms2_S r s B F):=
 ⟨Z,O,B,gA T (gA y l),a5,gA i (gA w u1),hB,h⟩
 have zr {B} (hB:1≤B) (hz:∀a b:ℕ,B≤b->Z*b<a->a<O*b->ly (ua*(2*a:ℕ)+ub*(2*b:ℕ)+u0)
  (va*(2*a:ℕ)+R*(2*b:ℕ)+v0)=0):=
  mk hB (gh ⟨0,0,0,fun a b hb L o=>by dsimp only[F];rw[hz a b hb L o,Int.cast_zero,ms2_b,cH]⟩)
 by_cases A:c=0
 · exact mk (ip 1) (gh ⟨0,0,0,fun _ _ _ _ _=>by dsimp only[F];rw[A,ms2_a,cH]⟩)
 have a3 (n k:ℤ) (hn:0≤n) (hk:n<k):ly n k=0:=by
  rw[<-gP hn,<-gP (hn.trans hk.le),lG,Nat.choose_eq_zero_of_lt (by omega),dW]
 have f (p q:ℤ) (a b:ℕ):p*((2*a:ℕ):ℤ)+q*(2*b:ℕ)=2*(p*a+q*b):=by
  rw[bS,bS,dX,eI,<-eF,<-eF,eG p 2,eG q 2,eF,eF]
 have I (p q:ℤ) (a b:ℕ):2*p*(a:ℤ)+2*q*b=2*(p*a+q*b):=by rw[eI,<-eF,<-eF]
 have dn (p q:ℤ) (a b:ℕ):-p*(a:ℤ)+-q*b= -(p*a+q*b):=by rw[neg_mul,neg_mul,<-neg_add]
 have lp {B} (hB:1≤B) (c':ℂ) (k:ℕ) (z p q:ℤ) (h:∀a b:ℕ,B≤b->Z*b<a->a<O*b->F a b=c'*(ly
  (p*(2*a:ℕ)+q*(2*b:ℕ)+z) k:ℂ)):=mk hB (gh ⟨C c'*(lM ℂ k).comp (X+C (z:ℂ)),p,q,fun a b hb L o=>by
    rw[h a b hb L o,<-lO,ms2_ce,Int.cast_add,Int.cast_add,bP,bP,d5,d5,Complex.ofReal_intCast,
     Complex.ofReal_intCast]⟩)
 let al:ℂ:=if v0 % 2=0 then 1 else -1;have j (k:ℕ) (x:ℤ) (hk:(k:ℤ)=2*x+v0):(((-1:ℤ)^k:ℤ):ℂ)=al:=by
  have m:(k:ℤ) % 2=v0 % 2:=by rw[hk,eH];exact Int.add_mul_emod_self_left v0 2 x
  dsimp only[al];split_ifs with e
  · rw[Even.neg_one_pow (even_iff_two_dvd.mpr (by omega)),Int.cast_one]
  · rw[Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)),Int.cast_neg,Int.cast_one]
 rcases hV with ⟨rfl,rfl⟩|cV|cV
 · by_cases hv:v0<0
   · exact zr (ip 1) fun _ _ _ _ _=>by rw[zero_mul,zero_mul,eu,ev];exact lE _ v0 hv
   · exact lp (ip 1) c v0.toNat u0 ua ub fun _ _ _ _ _=>by
      dsimp only[F];rw[zero_mul,zero_mul,eu,ev,gP (not_lt.mp hv)]
 · obtain⟨E,a7,ar⟩:=a1 (gA y l) (gA i w) cV;rcases hU with ⟨rfl,rfl⟩|cU|cU
   · by_cases hu:0≤u0
     · exact zr a7 fun a b hb L o=>by
        have:=ar a b hb L o;have:=f va R a b;rw[zero_mul,zero_mul,eu,ev];exact a3 u0 _ hu (by omega)
     · let s:=(-u0-1).toNat;have aP:u0= -((s+1:ℕ):ℤ):=by rw[bR,dV];omega
       refine lp a7 (c*al) s (v0+s) va R fun a b hb L o=>?_
       have J:=f va R a b;let V:=va*(2*a:ℕ)+R*(2*b:ℕ)+v0
       have D:(V.toNat:ℤ)=V:=gP (gA zero_le_two (by
        dsimp only[V];rw[J];exact mb m0.2.2.1 (ar a b hb L o)))
       dsimp only[F];rw[zero_mul,zero_mul,eu,ev,aP];change c*(ly _ V:ℂ)= _
       rw[<-D,lI,bP,j V.toNat _ (by rw[D];dsimp only[V];rw[J]),eH s,Nat.choose_symm_add,<-eF,<-lG,
        bR,D,add_assoc]
   · obtain⟨k2,t,aJ⟩:=a1 l i cU;rcases hD with ⟨bM,bL⟩| ⟨k3,_,bg⟩| ⟨k3,_,bg⟩
     · obtain rfl:=gS bM;obtain rfl:=gS bL;by_cases b9:u0<v0
       · exact zr t fun a b hb L o=>by
          rw[f ua ub];exact a3 _ _ (gA zero_le_two (mb m0.1 (aJ a b hb L o)))
           (Int.add_lt_add_left b9 _)
       · let g:=(u0-v0).toNat;have b8:(g:ℤ)=u0-v0:=gP (sub_nonneg.mpr (not_lt.mp b9))
         refine lp t c g u0 ua ub fun a b hb L o=>?_
         have iv:=aJ a b hb L o;have J:=f ua ub a b;let U:=ua*(2*a:ℕ)+ub*(2*b:ℕ)+u0
         have G:(U.toNat:ℤ)=U:=gP (gA zero_le_two (by dsimp only[U];rw[J];exact mb m0.1 iv))
         have H:g≤U.toNat:=Int.ofNat_le.mp (sub_nonneg.mp (by
          rw[G,b8];dsimp only[U];rw[J,add_sub_assoc,sub_sub_cancel]
          exact gA zero_le_two (mb m0.2.2.1 iv)))
         dsimp only[F];rw[show ua*(2*a:ℕ)+ub*(2*b:ℕ)+v0=((U.toNat-g:ℕ):ℤ) by
          rw[Int.ofNat_sub H,G,b8];dsimp only[U];rw[add_sub_assoc,sub_sub_cancel],
          show ly U ((U.toNat-g:ℕ):ℤ)=ly U.toNat (U.toNat-g:ℕ) by rw[G],lG,Nat.choose_symm H,<-lG,G]
     · refine mk (gA a7 (gD E k3)) (gi ⟨c,2*ua,2*ub,u0,2*va,2*R,v0,A,fun a b hb L o=>?_⟩)
       have i1:=ar a b (gA (gD _ _) hb) L o;have i2:=bg a b (gA (gE _ _) hb) L o
       have e1:=I va R a b;have e2:(2*ua-2*va)*(a:ℤ)+(2*ub-2*R)*b=2*((ua-va)*a+(ub-R)*b):=by
        rw[<-mul_sub,<-mul_sub,I]
       have g1:0≤2*va*(a:ℤ)+2*R*b+v0:=by rw[e1];exact gA zero_le_two (mb m0.2.2.1 i1)
       have g2:2*va*(a:ℤ)+2*R*b+v0≤2*ua*a+2*ub*b+u0:=by
        have h:=e2;rw[sub_mul,sub_mul,<-add_sub_add_comm] at h;clear*- m0 i2 h;omega
       refine⟨by rw[e1];exact m1 i1,by rw[e2];exact m1 i2,g1,g2,?_⟩;dsimp only[F]
       rw[f ua ub,<-I,f va R,<-I,show ly (2*ua*a+2*ub*b+u0) (2*va*a+2*R*b+v0)=_ by
        rw[<-gP (gA g1 g2),<-gP g1,lG],d5]
     · refine zr (gA t (gD k2 k3)) fun a b hb L o=>?_
       have i1:=aJ a b (gA (gD _ _) hb) L o;have i2:=bg a b (gA (gE _ _) hb) L o
       have e1:=f ua ub a b;have e2:=f va R a b
       rw[neg_sub,neg_sub,sub_mul,sub_mul,<-add_sub_add_comm] at i2
       exact a3 _ _ (e1▸gA zero_le_two (mb m0.1 i1)) (by clear*- m0 i2 e1 e2;omega)
   · obtain⟨k2,_,aJ⟩:=a1 l i cU
     have aY:al≠0:=by dsimp only[al];split_ifs;exacts[ms2_j,neg_ne_zero.mpr ms2_j]
     refine mk (gA a7 (gD E k2)) (gi ⟨c*al,2*(va-ua),2*(R-ub),v0-u0-1,2*va,2*R,v0,gq A aY,fun a b hb
      L o=>?_⟩)
     have i1:=ar a b (gA (gD _ _) hb) L o;have i2:=aJ a b (gA (gE _ _) hb) L o
     let K:=2*va*(a:ℤ)+2*R*b+v0;let S:=2*(-ua*(a:ℤ)+-ub*b)-u0-1
     let N:=2*(va-ua)*(a:ℤ)+2*(R-ub)*b+(v0-u0-1);have bI:K=2*(va*a+R*b)+v0:=by dsimp only[K];rw[I]
     have eD:(2*(va-ua)-2*va)*(a:ℤ)+(2*(R-ub)-2*R)*b=2*(-ua*a+-ub*b):=by
      rw[mul_sub,sub_sub_cancel_left,mul_sub,sub_sub_cancel_left,<-mul_neg,<-mul_neg,I]
     have eN:N=S+K:=by dsimp only[N,S,K];rw[I,sub_mul,sub_mul,<-add_sub_add_comm,dn,I];omega
     have s0:0≤S:=by dsimp only[S];clear*- m0 i2;omega
     have k0:0≤K:=by rw[bI];exact gA zero_le_two (mb m0.2.2.1 i1)
     refine⟨I va R a b▸m1 i1,eD▸m1 i2,k0,show K≤N from eN.symm▸le_add_of_nonneg_left s0,?_⟩
     dsimp only[F];rw[show ua*(2*a:ℕ)+ub*(2*b:ℕ)+u0= -((S.toNat+1:ℕ):ℤ) by
      rw[bR,dV,gP s0,f];dsimp only[S];rw[dn];omega,
      show va*(2*a:ℕ)+R*(2*b:ℕ)+v0=(K.toNat:ℤ) by rw[gP k0,bI,f],lI,bP,
      j K.toNat _ ((gP k0).trans bI),d5,show N.toNat=S.toNat+K.toNat from
      eN▸Int.toNat_add s0 k0,eF]
 · obtain⟨B,a7,ar⟩:=a1 (gA y l) (gA i w) cV;refine zr a7 fun a b hb L o=>?_
   have i1:=ar a b hb L o;rw[neg_mul,neg_mul,<-neg_add] at i1;rw[f va R];exact lE _ _ (by omega)
private lemma ms2_ml (P Q : lg) (g : Q ≠ 0) (l : ms2_U P = ms2_U Q) : ms2_w P Q (ms2_O P / ms2_O
 Q)/\∃ T : ℕ,∀ t,T≤t->Q.eval (t : ℂ)≠0:=by
 refine⟨?_,?_⟩
 · set d:=ms2_U Q
   have c R (be:ms2_U R=d):gd (fun t:ℕ=>R.eval (t:ℂ)/(t:ℂ)^d) gf (nhds (ms2_O R)):=by
    have h:∀k∈range (d+1),gd (fun t:ℕ=>R.coeff k*((t:ℂ)^k/(t:ℂ)^d)) gf (nhds (if k=d then R.coeff d
     else 0)):=fun k m=>by
     have hk':=je m;by_cases b:k=d
     · rw[if_pos b];refine tendsto_const_nhds.congr' ((iB 1).mono fun t ht=>by
        dsimp only;rw[b,div_self (gr d (gn (iG ht))),eo])
     · rw[if_neg b]
       have i:gd (fun t:ℕ=>((t:ℝ)⁻¹)^(d-k)) gf (nhds 0):=by
        rw[<-zero_pow (by clear*- hk' b;omega:d-k≠0)]
        exact(tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (d-k)
       have a:=(Complex.continuous_ofReal.continuousAt.tendsto.comp i).const_mul (R.coeff k)
       rw[Complex.ofReal_zero,ms2_b] at a;refine a.congr' ((iB 1).mono fun t ht=>?_)
       simp only[Function.comp_apply,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast,
        inv_pow];rw[<-pow_sub_mul_pow (t:ℂ) (Nat.lt_succ_iff.mp hk'),eG _ ((t:ℂ)^k),
         div_mul_eq_div_div,div_self (gr k (gn (iG ht))),one_div]
    have e:=tendsto_finsetSum (range (d+1)) h
    rw[io d (fun _ _ m=>if_neg m) (jf (gQ (hC d))),if_pos rfl,<-be,cP] at e
    refine e.congr' ?_;filter_upwards [iB 1] with t _
    unfold ms2_U at be ⊢;rw[cW,be,sum_div];exact gF rfl fun _ _=>(mul_div_assoc _ _ _).symm
   refine((c P l).div (c Q rfl) (gm g)).congr' ?_;filter_upwards [iB 1] with t ht
   exact div_div_div_cancel_right₀ (gr d (gn (iG ht))) _ _
 · classical
   exact⟨(Q.roots.toFinset.preimage Nat.cast (Nat.cast_injective.injOn)).sup id+1,
    fun t ht hz=>not_lt_of_ge ht (jN (le_sup (f:=id) (mem_preimage.mpr
     (Multiset.mem_toFinset.mpr ((jT g).mpr hz)))))⟩
private lemma ms2_z9 (Q : lg) (a : Q ≠ 0) : ∃(N D:lg) (T:ℕ),N≠0/\D≠0/\ms2_E T N D (fun t=>Q.eval
 (t:ℂ))/\ms2_w N D 1:=by
 let N:=Q.comp (X+C 1);have e:N.natDegree=Q.natDegree:=by rw[eP,jU,eo]
 have b:N.leadingCoeff=Q.leadingCoeff:=by rw[jp (jU (1:ℂ)▸one_ne_zero),(iE 1).leadingCoeff,one_pow,
  eo]
 obtain⟨c,T,d⟩:=ms2_ml N Q a e;unfold ms2_O at c;rw[b,div_self (gm a)] at c
 exact⟨N,Q,T,fun h=>gm a (by rw[<-b,h,leadingCoeff_zero]),a,fun t ht=>⟨d t ht,d t ht,by
  dsimp only;rw[ms2_f,cy,ms2_3,ms2_1,bR,dV,eG]⟩,c⟩
private lemma ms2_m2 (A K : ℕ) (O L : ℤ) (F : 1 ≤ K) (H : K < A) : ∃(N D:lg) (ρ:ℝ) (T:ℕ),1 <
 ρ/\N≠0/\D≠0/\ ms2_E T N D (fun s=>((((A:ℤ)*s+O).toNat.choose ((K:ℤ)*s + L).toNat:ℕ):ℂ))/\ms2_w N D
 ρ:=by
 let M:=A-K;have i:1≤M:=Nat.sub_pos_of_lt H;have e:K+M=A:=hO H.le
 clear_value M;let o (S:ℕ) (Z:ℤ):lg:=∏j∈range S,(C (S:ℂ)*X+C ((Z+j+1:ℤ):ℂ))
 have Q (S:ℕ) (hS:1≤S) (Z:ℤ):(o S Z).natDegree=S/\(o S Z).leadingCoeff=(S:ℂ)^S/\o S Z≠0:=by
  have R (j:ℕ):(C (S:ℂ)*X+C ((Z+j+1:ℤ):ℂ)).natDegree=1:=by
   rw[natDegree_add_C,gl (gn (iG hS)),aE]
  have p:∀j∈range S,C (S:ℂ)*X+C ((Z+j+1:ℤ):ℂ)≠0:=fun j _ h=>one_ne_zero ((R j).symm.trans (h▸aC))
  exact⟨by rw[natDegree_prod _ _ p];simp only[R,sum_const,card_range,smul_eq_mul,eo],
   by rw[leadingCoeff_prod];simp only[leadingCoeff,R,cK,cI,coeff_X_one,coeff_C_succ,eo,eu,
    prod_const,card_range],prod_ne_zero_iff.mpr p⟩
 let N:=o A O;let D:=o K L*o M (O-L);obtain⟨bC,b5,y⟩:=Q A (F.trans H.le) O;obtain⟨w,b8,k⟩:=Q K F L
 obtain⟨bE,b6,l⟩:=Q M i (O-L);have q:D≠0:=gq k l
 obtain⟨I,x,aD⟩:=ms2_ml N D q (by unfold ms2_U;rw[bC,ib k l,w,bE,e])
 let ρ:ℝ:=(A:ℝ)^A/((K:ℝ)^K*(M:ℝ)^M)
 unfold ms2_O at I;rw[b5,c4,b8,b6,show (A:ℂ)^A/((K:ℂ)^K*(M:ℂ)^M)=(ρ:ℂ) by simp only[ρ,
  Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]] at I
 have ao:1 < ρ:=by
  have W:(0:ℝ)<K:=Nat.cast_pos.mpr F;have U:(0:ℝ)<M:=Nat.cast_pos.mpr i
  rw[one_lt_div (mul_pos (pow_pos W K) (pow_pos U M)),<-e,pow_add]
  exact mul_lt_mul (pow_lt_pow_left₀ (Nat.cast_lt.mpr (e.symm▸H)) W.le (iG F)) (pow_le_pow_left₀
   U.le (Nat.cast_le.mpr (Nat.le_add_left M K)) M) (pow_pos U M) (pow_nonneg (hE _) K)
 have V n S:((n+S).factorial:ℂ)=(n.factorial:ℂ)*∏j∈range S,((n+j+1:ℕ):ℂ):=by
  induction S with
 |zero=>rw[Nat.add_zero,dL,eo]
 |succ S ih=>rw[dK,<-eF,<-ih,<-Nat.add_assoc,Nat.factorial_succ,bS,eG _ ((n+S).factorial:ℂ)]
 have a5 (t S u:ℕ) (Z:ℤ) (hu:(u:ℤ)=(S:ℤ)*t+Z):(o S Z).eval (t:ℂ)=∏j∈range S,((u+j+1:ℕ):ℂ):=by
  simp only[o,eval_prod,cy,cx,ms2_1,ms2_3];refine prod_congr rfl fun j _=>?_
  rw[show ((u+j+1:ℕ):ℂ)=(((u+j+1:ℕ):ℤ):ℂ) from (d5 _).symm,Int.natCast_add,Int.natCast_add,hu]
  simp only[Int.cast_add,bP,d5,Int.natCast_one,Int.cast_one,add_assoc]
 refine⟨N,D,ρ,max x (O.natAbs+L.natAbs+2),ao,y,q,fun t ht=>?_,I⟩
 have f:O.natAbs+L.natAbs+2≤t:=gA (gE _ _) ht
 have g (S:ℕ) (hS:1≤S):(t:ℤ)≤(S:ℤ)*t:=le_mul_of_one_le_left (hE t) (Int.ofNat_le.mpr hS)
 have E:=g A (F.trans H.le);have B:=g K F;have z:=g M i
 let b:=((A:ℤ)*t+O).toNat;let a:=((K:ℤ)*t+L).toNat;let c:=b-a
 have J:(b:ℤ)=(A:ℤ)*t+O:=gP (by clear*- f E;omega);have P:(a:ℤ)=(K:ℤ)*t+L:=gP (by clear*- f B;omega)
 have r:(A:ℤ)*t=(K:ℤ)*t+(M:ℤ)*t:=by rw[<-e,bR,add_mul]
 have d:a≤b:=by clear*- J P r f z;omega
 have aB:(c:ℤ)=(M:ℤ)*t+(O-L):=by rw[Int.ofNat_sub d,J,P,r,add_sub_add_comm,add_sub_cancel_left]
 have Y (S u:ℕ) (Z:ℤ) (hu:(u:ℤ)=(S:ℤ)*t+Z):((S:ℤ)*((t+1:ℕ):ℤ)+Z).toNat=u+S:=by
  rw[bR,dV,eI,eo,add_right_comm,<-hu,<-bR];exact Int.toNat_natCast _
 refine⟨gn (iG (Nat.choose_pos d)),aD t (gA (gD _ _) ht),?_⟩
 have G {u v:ℕ} (h:v≤u):(u.choose v:ℂ)*v.factorial*(u-v).factorial=u.factorial:=by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
 have m:=G (Nat.add_le_add d H.le)
 rw[show b+A-(a+K)=c+M by clear*- e d;omega] at m
 apply gw (gq (gn (go (a+K))) (gn (go (c+M))));dsimp only
 rw[Y A b O J,Y K a L P,eF,<-eF ((b+A).choose (a+K):ℂ),m,V b A,<-a5 t A b O J,<-G d,cx,a5 t K a L P,
  a5 t M c (O-L) aB,V a K,V c M];ring
private lemma ms2_nf (Q : lg) (n t : ℕ) (ht : 1 ≤ t) : ‖∑ i ∈ range n, Q.coeff i * (t : ℂ) ^ i‖ ≤
 (∑ i ∈ range n, ‖Q.coeff i‖)*(t : ℝ)^(n - 1):=(norm_sum_le _ _).trans (by
 rw[fs];refine sum_le_sum fun i hi=>?_;rw[norm_mul,norm_pow,Complex.norm_natCast]
 exact ms2_a1 (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht) (by have:=je hi;omega)) (norm_nonneg _))
private lemma ms2_na {o : ℕ -> ℂ} {D L : lg} {E : ℝ} {z : ℕ} (U : 1 < E) (A : ms2_E z D L o)
 (V : ms2_w D L E) (Q : lg) : gd (fun t : ℕ=>‖Q.eval (t : ℂ)‖ / ‖o t‖) gf (nhds 0):=by
 let r:ℝ:=(1+E)/2;have K:1<r:=by
  rwa[lt_div_iff₀ two_pos,en,<-one_add_one_eq_two,add_lt_add_iff_left]
 have b:0<r:=zero_lt_one.trans K;have g:=continuous_norm.continuousAt.tendsto.comp V
 rw[Complex.norm_of_nonneg (zero_lt_one.trans U).le] at g;obtain⟨j,ap⟩:=Filter.eventually_atTop.mp
  (((tendsto_order.mp g).1 r (by rwa[div_lt_iff₀ two_pos,mul_two,add_lt_add_iff_right])).mono fun
   _=>iq);let S:=max z (max j 1);have p:z≤S:=gD _ _
 have W:j≤S:=gA (gD _ _) (gE _ _);have Y:1≤S:=gA (gE _ _) (gE _ _);have aB k:‖o S‖*r^k≤‖o
  (S+k)‖:=by
  induction k with
  |zero=>rw[Nat.add_zero,pow_zero,eo]
  |succ k ih=>
    obtain⟨_,b8,v⟩:=A (S+k) (p.trans (kK S k))
    rw[<-Nat.add_assoc,show o (S+k+1)=D.eval ((S+k:ℕ):ℂ)/L.eval ((S+k:ℕ):ℂ)*o (S+k) by
     rw[div_mul_eq_mul_div,jE b8,eG,v,eG],norm_mul,cg,<-eF,eG _ ‖o (S+k)‖]
    exact(iC ih b.le).trans (ms2_a1 (ap _ (W.trans (kK S k))) (norm_nonneg _))
 let d:=ms2_U Q;let C:=∑i∈range (d+1),‖Q.coeff i‖
 have N:=(tendsto_pow_const_div_const_pow_of_one_lt d K).const_mul (C*r^S/‖o S‖)
 rw[mul_zero] at N;refine squeeze_zero' ((iB S).mono fun _ _=>div_nonneg (norm_nonneg _)
   (norm_nonneg
  _)) ((iB S).mono fun t ht=>?_) N
 refine(div_le_div₀ (iQ (sum_nonneg fun _ _=>norm_nonneg _) (pow_nonneg (hE t) d)) (by
  rw[cW];exact ms2_nf Q (d+1) t (gA Y ht)) (mul_pos (norm_pos_iff.mpr (A S p).1) (pow_pos b _)) (by
   have u:=aB (t-S);rwa[hO ht] at u)).trans_eq ?_
 rw[show r^(t-S)=r^t/r^S by rw[jE (gr S b.ne'),<-pow_add,Nat.sub_add_cancel ht],eL,eL,eL,eL,
  mul_inv,mul_inv,inv_inv];dsimp only[C];ring
private lemma ms2_n1 {P : lg} {o H : ℕ -> ℂ} {D L q Z : lg} {E a5 : ℝ} {z : ℕ} (hP : P ≠ 0) (U : 1 <
 E) (aM : L ≠ 0) (A : ms2_E z D L o) (V : ms2_w D L E) (h2 : (∀ t : ℕ, z ≤ t -> H t = 0) \/ (q ≠ 0
 /\ Z ≠ 0 /\ ms2_E z q Z H /\ ms2_w q Z a5)) (J : ∀ t : ℕ, z ≤ t -> o t + H t = P.eval
 (t : ℂ)) : False:=by
 have O:=ms2_na U A V
 rcases h2 with bp| ⟨_,_,b9,aj⟩
 · exact one_ne_zero (tendsto_nhds_unique ((O P).congr' ((iB z).mono fun t ht=>by
    rw[<-J t ht,bp t ht,eu,div_self (norm_ne_zero_iff.mpr (A t ht).1)])) tendsto_const_nhds).symm
 · let Δ:lg:=D*Z-q*L;let B:lg:=L*(Z*P.comp (X+1)-q*P)
   have l t (ht:z≤t):Δ.eval (t:ℂ)*o t=B.eval (t:ℂ):=by
    have R:=J (t+1) (ms2_a4 ht);rw[bR,dV] at R;simp only[Δ,B,cz,cx,ms2_f,cy,ms2_3,cG]
    linear_combination -Z.eval (t:ℂ)*(A t ht).2.2-L.eval (t:ℂ)*(b9 t ht).2.2+L.eval (t:ℂ)*Z.eval
     (t:ℂ)*R-L.eval (t:ℂ)*q.eval (t:ℂ)*J t ht
   by_cases c:Δ=0
   · have aT:a5=E:=Complex.ofReal_injective (tendsto_nhds_unique (V.congr' ((iB z).mono fun t ht=>by
      have I:=gH (eval (t:ℂ)) c;rw[cz,cx,cx,cH] at I
      rw[div_eq_div_iff (A t ht).2.1 (b9 t ht).2.1];exact gS I)) aj).symm
     have u:Z*P.comp (X+1)-q*P=0:=ae (gR (nM B z fun t ht=>by
      have u:=(l t ht).symm;rwa[c,cH,ms2_a] at u)) aM
     obtain⟨NP,x,w,_,_,bo,aK⟩:=ms2_z9 P hP
     exact U.ne' (aT.symm.trans (Complex.ofReal_injective (tendsto_nhds_unique (aj.congr' ((iB (max
      z w)).mono fun t ht=>by
       obtain⟨b6,aN,G⟩:=bo t (gA (gE _ _) ht);dsimp only at G;rw[bR,dV] at G
       have I:=gH (eval (t:ℂ)) u;simp only[cz,cx,ms2_f,cy,ms2_3,cG,cH] at I
       rw[div_eq_div_iff (b9 t (gA (gD _ _) ht)).2.1 aN]
       exact gw b6 (by rw[eG (q.eval _),eF,<-gS I,<-eF,eG (x.eval _),eF,G,<-eF,eG (Z.eval _)])))
        aK)))
   · have aU:gd (fun t:ℕ=>‖Δ.eval (t:ℂ)‖) gf (nhds 0):=(O B).congr' ((iB z).mono fun t ht=>by
      rw[<-l t ht,norm_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (A t ht).1)])
     clear_value Δ B;have F:0<‖Δ.leadingCoeff‖:=norm_pos_iff.mpr (gm c)
     let d:=Δ.natDegree;let a:=∑i∈range d,‖Δ.coeff i‖
     have aA (t:ℕ) (ht:1≤t):‖Δ.leadingCoeff‖*(t:ℝ)^d-a*(t:ℝ)^(d-1)≤‖Δ.eval (t:ℂ)‖:=by
      rw[cW,dH];have s:=ms2_nf Δ d t ht
      have h:=norm_sub_le (∑i∈range d,Δ.coeff i*(t:ℂ)^i+Δ.coeff d*(t:ℂ)^d) (∑i∈range d,Δ.coeff
       i*(t:ℂ)^i);rw[add_sub_cancel_left,norm_mul,norm_pow,Complex.norm_natCast] at h
      exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right s _))
     obtain⟨m,a8⟩:=Filter.eventually_atTop.mp ((tendsto_order.mp aU).2 (‖Δ.leadingCoeff‖ / 2)
      (half_pos F));obtain⟨M,hM⟩:=exists_nat_gt (a/‖Δ.leadingCoeff‖+1)
     let t:=max m (max M 1);have e:1≤t:=gA (gE _ _) (gE _ _);have T:=aA t e;have bq:=a8 t (gD _ _)
     have y:(1:ℝ)≤(t:ℝ)^(d-1):=one_le_pow₀ (Nat.one_le_cast.mpr e);rcases hd:d with _|d'
     · dsimp only[a] at T;rw[hd,dI,pow_zero,eo,zero_mul,cs] at T
       exact not_lt_of_ge T (bq.trans (half_lt_self F))
     · have tM:=(div_lt_iff₀ F).mp (lt_sub_iff_add_lt.mpr (gB hM (Nat.cast_le.mpr (gA (gD M 1) (gE m
        _)))));rw[sub_mul,en,eG] at tM;rw[hd,bm,pow_succ',<-eF,<-sub_mul] at T;rw[hd,bm] at y
       exact not_lt_of_ge ((half_lt_self F).le.trans ((le_mul_of_one_le_right F.le y).trans ((iC
        (le_sub_iff_add_le.mpr (eH a _▸le_sub_iff_add_le.mp tM.le)) (pow_nonneg (hE t)
         d')).trans T)))
        bq
private lemma ms2_t1 {r s y w : ℚ} {B G Z L : ℕ} {O : Fin 4 -> ℝ × ℝ} {F : ℕ -> ℕ -> ℂ} (am : 1 ≤ B)
 (E : ms2_L r s Z L) (hj : ∀ k : Fin 4, (O k).1 ≠ 0 \/ (O k).2 ≠ 0 -> ((O k).1 : ℂ) * (2 * Z : ℕ) +
 ((O k).2 : ℂ) * (2 * L : ℕ) ≠ 0) (i : Fin 4) (T : y ≤ r) (U : s ≤ w) (R : G ≤ B) (cO : ms2_B y w G
 F \/ ms2_S y w G F) (V : ms2_D y w G F = O i) : ms2_I r s B Z L F\/ms2_t Z L F:=by
 have W {a b:ℕ} (hb:B≤b) (I:r*(b:ℚ)<a) (h2:(a:ℚ)<s*b):G≤b/\y*(b:ℚ)<a/\(a:ℚ)<w*b:=⟨gA R
  hb,gC (iC T (hE _)) I,gB h2 (iC U (hE _))⟩;by_cases c:ms2_B y w G F
 · have m:(c.choose_spec.choose,c.choose_spec.choose_spec.choose)=O i:=by
    rw[<-V,ms2_D,dif_pos c]
   refine gh ⟨c.choose,_,_,or_iff_not_imp_left.mpr fun hz=>?_,fun a b hb I h2=>
    c.choose_spec.choose_spec.choose_spec a b (W hb I h2).1 (W hb I h2).2.1 (W hb I h2).2.2⟩
   have I:=hj i (by rw[<-m];exact not_and_or.mp hz);rwa[<-m] at I
 · rcases ae cO c with ⟨c',J,H,M,A,z,P,S,Q⟩;right
   let d:ℤ:=A*Z+z*L;let e:ℤ:=J*Z+H*L
   have g:=W (jt B E.1) (E.2 B am).1 (E.2 B am).2;have bc:=Q (Z*B) (L*B) g.1 g.2.1 g.2.2
   have K {x:ℤ} (hx:1≤x*B):1≤x:=Int.add_one_le_iff.mpr (not_le.mp fun h=>
    not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (hE B)) (gB Int.zero_lt_one hx))
   have hK:1≤d:=K (by have h:=bc.1;rwa[bS,bS,<-eF,<-eF,<-add_mul] at h);have e5:1≤e-d:=K (by
    have h:=bc.2.1;rwa[bS,bS,<-eF,<-eF,<-add_mul,sub_mul,sub_mul,<-add_sub_add_comm] at h)
   have d0:=gA zero_le_one hK;have ed:=lt_of_sub_pos (gB Int.zero_lt_one e5);have e0:=d0.trans
    ed.le
   obtain⟨N,D,ρ,an,q,o,p,u,v⟩:=ms2_m2 e.toNat d.toNat M P (Int.ofNat_le.mp (gP d0▸hK))
    (Int.ofNat_lt.mp (by rwa[gP d0,gP e0]))
   have n t (ht:B≤t):F (Z*t) (L*t)= c'*((((e.toNat:ℤ)*t+M).toNat.choose
    ((d.toNat:ℤ)*t+P).toNat:ℕ):ℂ):=by
    have j:=gA am ht;have f:=W (gA ht (jt t E.1)) (E.2 t j).1 (E.2 t j).2
    rw[(Q _ _ f.1 f.2.1 f.2.2).2.2.2.2,show J*((Z*t:ℕ):ℤ)+H*(L*t:ℕ)=(e.toNat:ℤ)*t by
     rw[gP e0,bS,bS,<-eF,<-eF,<-add_mul],show A*((Z*t:ℕ):ℤ)+z*(L*t:ℕ)=(d.toNat:ℤ)*t by
      rw[gP d0,bS,bS,<-eF,<-eF,<-add_mul]]
   refine⟨N,D,ρ,max an B,q,o,p,fun t ht=>?_,v⟩
   have Y:=u t (gA (gD _ _) ht);have l:=gA (gE _ _) ht;dsimp only;rw[n t l,n (t+1) (ms2_a4 l)]
   exact⟨gq S Y.1,Y.2.1,by rw[<-eF,eG _ c',eF,Y.2.2,<-eF,eG c',eF]⟩
private lemma ms2_e8 {r s : ℚ} {B Z L : ℕ} (am : 1 ≤ B) (S : ms2_L r s Z L) {F G : ℕ -> ℕ -> ℂ}
 (hF : ms2_I r s B Z L F \/ ms2_t Z L F) (hG : ms2_I r s B Z L G \/ ms2_t Z L G) : ms2_V r s B (fun
 a b=>F a b*G a b)\/ms2_t Z L (fun a b=>F a b*G a b):=by
 have pm {I J K M:lg} {x y:ℕ} {u v:ℕ->ℂ} {a b:ℂ} (p:ms2_E x I J u) (q:ms2_E y K M v)
  (n:ms2_w I J a) (m:ms2_w K M b):ms2_E (max x y) (I*K) (J*M) (fun t=>u t*v t)/\
  ms2_w (I*K) (J*M) (a*b):=⟨fun t ht=>let ⟨c,d,e⟩:=p t (gA (gD _ _) ht)
   let ⟨f,g,h⟩:=q t (gA (gE _ _) ht)
   ⟨gq c f,by rw[cx];exact gq d g,by rw[cx,cx,mul_mul_mul_comm,e,h,<-mul_mul_mul_comm]⟩,
   by simpa only[ms2_w,cx,mul_div_mul_comm] using n.mul m⟩
 have aO (U V:ℕ->ℕ->ℂ) (hU:ms2_I r s B Z L U) (hV:ms2_t Z L V):ms2_V r s B (fun a b=>U a b*V a
  b)\/ms2_t Z L (fun a b=>U a b*V a b):=by
  obtain⟨f,α,β,cQ,hf⟩:=hU;let Q:lg:=f.comp (C ((α:ℂ)*(2*Z:ℕ)+(β:ℂ)*(2*L:ℕ))*X);by_cases d:Q=0
  · refine gh ⟨0,0,0,0,0,0,fun a b hb h1 h2=>?_⟩;dsimp only;rw[hf a b hb h1 h2,cH,ms2_a]
    have c:f.eval 0=0:=by
     simpa only[Q,ms2_f,cx,ms2_3,ms2_b,cH] using gH (eval 0) d
    rcases cQ with ⟨rfl,rfl⟩|bd
    · rw[Complex.ofReal_zero,ms2_a,ms2_a,eu,c,ms2_a]
    · have K:Q.natDegree=f.natDegree:=by rw[eP,gl bd,aE,eo]
      rw[h9 (K.symm.trans (d▸aC))] at c ⊢;rw[ms2_1] at c ⊢;rw[c,ms2_a]
  · obtain⟨N,D,ρ,an,O,W,hD,l,Y⟩:=hV;obtain⟨i,E,K,J,H,M,bL⟩:=ms2_z9 Q d
    have h t (ht:B≤t):U (Z*t) (L*t)=Q.eval (t:ℂ):=by
     have e:=gA am ht;rw[hf _ _ (gA ht (jt t S.1)) (S.2 t e).1 (S.2 t e).2,ms2_cx,ms2_2t]
    obtain⟨e,w⟩:=pm M l bL Y;exact gi ⟨i*N,E*D,ρ,max B (max K an),O,gq J W,gq H hD,fun t ht=>by
     have g:=gA (gD _ _) ht;have u:=e t (gA (gE _ _) ht);dsimp only at u ⊢
     rwa[h t g,h (t+1) (ms2_a4 g)],en (ρ:ℂ)▸w⟩
 rcases hF with pF|rF<;>rcases hG with pG|rG
 · obtain⟨p,u,v,_,hp⟩:=pF;obtain⟨q,w,z,_,hq⟩:=pG
   exact gh ⟨p,q,u,v,w,z,fun a b hb c1 c2=>by dsimp only;rw[hp a b hb c1 c2,hq a b hb c1 c2]⟩
 · exact aO F G pF rG
 · rcases aO G F pG rF with ⟨p,q,u,v,w,z,hz⟩| ⟨N,D,ρ,T,hρ,W,hD,hr,hl⟩
   · exact gh ⟨p,q,u,v,w,z,fun a b hb c1 c2=>(eG _ _).trans (hz a b hb c1 c2)⟩
   · exact gi ⟨N,D,ρ,T,hρ,W,hD,fun t ht=>by dsimp only;have u:=hr t ht;rwa[eG (F _ _),eG (F _ _)],
    hl⟩
 · obtain⟨j,D,a,x,u,n,R,p,E⟩:=rF;obtain⟨N,k,b,y,o,v,P,q,A⟩:=rG;obtain⟨e,w⟩:=pm p q E A
   exact gi ⟨j*N,D*k,a*b,_,one_lt_mul_of_lt_of_le u o.le,gq n v,gq R P,e,Complex.ofReal_mul a b▸w⟩
private lemma ms2_e7 {r s : ℚ} {B Z L : ℕ} (y : 1 ≤ B) (j : ms2_L r s Z L) {q : lg} (x : q ≠ 0) {U
 V : ℕ -> ℕ -> ℂ} (A : ms2_t Z L U) (l : ms2_V r s B V) (k : ∀ t, B ≤ t -> U (Z * t) (L * t) + V (Z
 * t) (L * t) = q.eval (t : ℂ)) : False:=by
 obtain⟨N,D,ρ,T,p,_,d,n,o⟩:=A;obtain⟨h,i,u,v,w,z,f⟩:=l
 let Q:lg:=h.comp (C ((u:ℂ)*(2*Z:ℕ)+(v:ℂ)*(2*L:ℕ))*X)*i.comp (C ((w:ℂ)*(2*Z:ℕ)+(z:ℂ)*(2*L:ℕ))*X)
 have a (t:ℕ) (ht:B≤t):V (Z*t) (L*t)=Q.eval (t:ℂ):=by
  have b:=gA y ht;rw[f _ _ (gA ht (jt t j.1)) (j.2 t b).1 (j.2 t b).2]
  rw[cx,ms2_cx,ms2_cx,ms2_2t,ms2_2t]
 by_cases m:Q=0
 · exact ms2_n1 (q:=1) (Z:=1) (a5:=1) x p d (fun t ht=>n t (gA (gE _ _) ht)) o (gh fun t ht=>(a t
    (gA (gD _ _) ht)).trans (by rw[m,cH]))
    fun t ht=>k t (gA (gD _ _) ht)
 · obtain⟨E,F,G,nP,g,e,lP⟩:=ms2_z9 Q m
   exact ms2_n1 x p d (fun t ht=>n t (gA (gD _ _) (gA (gE _ _) ht))) o (gi ⟨nP,g,fun t ht=>by
     have c:=gA (gD _ _) ht;rw[a t c,a (t+1) (ms2_a4 c)]
     exact e t (gA (gE _ _) (gA (gE _ _) ht)),lP⟩) fun t ht=>k t (gA (gD _ _) ht)
private lemma ms2_ra {r s : ℚ} (ak : 1 ≤ r) (co : r < s) (O : Fin 4 -> ℝ × ℝ) : ∃ Z L : ℕ,
 ms2_L r s Z L/\∀ k,(O k).1≠0\/(O k).2≠0->((O k).1 : ℂ)*(2*Z : ℕ)+((O k).2 : ℂ)*(2*L : ℕ)≠0:=by
 let d9 (k:Fin 5):ℚ:=r+((k.1+1:ℕ):ℚ)/6*(s-r);have s0:0<s-r:=sub_pos.mpr co
 have s6:(0:ℚ)<6:=by norm_num
 have q:(univ.image fun k:Fin 5=>((d9 k:ℚ):ℝ)).card=5:=card_image_of_injective _ fun a b h=>gI
  (Nat.succ.inj (Nat.cast_injective ((div_left_inj' s6.ne').mp
   (gw s0.ne' (add_left_cancel (Rat.cast_injective h))))))
 obtain⟨_,l,m⟩:=not_subset.mp fun h: _⊆univ.image fun k:Fin 4=> -(O k).2/(O k).1=>
  not_lt_of_ge (gA (jX h) card_image_le) (by rw[q];exact hC 4)
 obtain⟨k,_,rfl⟩:=mem_image.mp l;let T:=d9 k
 have d8:r<T/\T<s:=⟨lt_add_of_pos_right r (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _))
  s6) s0),by rw[<-add_sub_cancel r s];exact add_lt_add_right ((mul_lt_iff_lt_one_left s0).mpr
   ((div_lt_one s6).mpr (Nat.cast_lt.mpr (Nat.succ_lt_succ k.2)))) r⟩
 let L:=T.den;let Z:=T.num.toNat;have A:1≤L:=T.pos;have e9:(Z:ℚ)=T*L:=by
  rw[show (Z:ℚ)=(T.num:ℚ) by exact_mod_cast gP (Rat.num_nonneg.mpr ((gA zero_le_one ak).trans
   d8.1.le)),<-Rat.mul_den_eq_num]
 clear_value Z L;refine⟨Z,L,⟨A,fun t ht=>?_⟩,fun i cA hc=>?_⟩
 · have e:(0:ℚ)<(L*t:ℕ):=Nat.cast_pos.mpr (Nat.mul_pos A ht)
   rw[bS,bS,e9,eF,<-bS];exact⟨mul_lt_mul_of_pos_right d8.1 e,mul_lt_mul_of_pos_right d8.2 e⟩
 · have d:(O i).1*(2*Z:ℕ)+(O i).2*(2*L:ℕ)=0:=by simpa only[Complex.add_re,Complex.mul_re,q5,q4,
    Complex.natCast_re,Complex.natCast_im,mul_zero,cs,Complex.zero_re] using gH Complex.re hc
   rw[bS,bS,dX,(by exact_mod_cast e9:(Z:ℝ)=T*L)] at d
   have c:(O i).1*T+(O i).2=0:=gw (gq two_ne_zero (gn (iG A):(L:ℝ)≠0)) (by linear_combination d)
   by_cases e8:(O i).1=0
   · rw[e8,zero_mul,ev] at c;exact cA.elim (· e8) (· c)
   · exact m (mem_image.mpr ⟨i,gj _,by rw[div_eq_iff e8,eG,eq_neg_of_add_eq_zero_left c]⟩)
private lemma po (m : ℕ) :
 (∃(c:lm->lm->ℂ) (ua ub u0 va vb v0:lm->lm->ℤ),∀a b:ℕ,b < a->0 < b ->(Nat.card (mE ![a,b] m):ℂ) =
    Matrix.det fun i j:lm =>c i j*(ly (ua i j*(a:ℤ)+ub i j*(b:ℤ)+u0 i j)
      (va i j*(a:ℤ)+vb i j*(b:ℤ)+v0 i j):ℂ)) ↔
 m≤1:=by
 refine⟨?_,fun hm=>by obtain⟨u,v,w,k,_,h⟩:=ms2_f0 hm;exact⟨fun _ _=>1,u,v,w,0,0,k,fun a b p q=>by
  simpa only[en,Pi.zero_apply,zero_mul,ev] using h a b p q⟩⟩
 rintro ⟨c,ua,ub,u0,va,vb,v0,cN⟩;by_contra hgt
 let E (i j:lm) (a b:ℕ):=(if i=0/\j=1 then -c 0 1 else c i j)* (ly (ua i j*(2*a:ℕ)+ub i
  j*(2*b:ℕ)+u0 i j) (va i j*(2*a:ℕ)+vb i j*(2*b:ℕ)+v0 i j):ℂ)
 let d p q (h:p<q) i j:=ms2_pl p q h (if i=0/\j=1 then -c 0 1 else c i j) (ua i j) (ub i
  j) (u0 i j) (va i j) (vb i j) (v0 i j);obtain⟨r1,s1,y,l1,g1,_,P,Q⟩:=d 1 2 one_lt_two 0 0
 obtain⟨J,G,x,K,g2,u2,_,U⟩:=d r1 s1 g1 1 1;obtain⟨H,F,o,g,g3,z,_,R⟩:=d J G g2 0 1
 obtain⟨r,s,n,l4,co,f,_,S⟩:=d H F g3 1 0;clear d
 let B:=max (max y x) (max o n);have am:1≤B:=gA P (gA (gD _ _) (gD _ _))
 have b1:y≤B:=gA (gD _ _) (gD _ _);have b2:x≤B:=gA (gE _ _) (gD _ _)
 have b3:o≤B:=gA (gD _ _) (gE _ _);have b4:n≤B:=gA (gE _ _) (gE _ _);have ak:(1:ℚ)≤r:=gA l1 (gA K
  (gA g l4))
 let O:=![ms2_D r1 s1 y (E 0 0),ms2_D H F o (E 0 1),ms2_D r s n (E 1 0),ms2_D J G x (E 1 1)]
 obtain⟨Z,L,I,hj⟩:=ms2_ra ak co O
 have aw:∀ i j:lm,ms2_I r s B Z L (E i j)\/ms2_t Z L (E i j)
 | ⟨0,_⟩,⟨0,_⟩=>ms2_t1 am I hj 0 (gA K (gA g l4)) (gA f (gA z u2)) b1 Q rfl
 | ⟨0,_⟩,⟨1,_⟩=>ms2_t1 am I hj 1 l4 f b3 R rfl
 | ⟨1,_⟩,⟨0,_⟩=>ms2_t1 am I hj 2 (ip _) (ip _) b4 S rfl
 | ⟨1,_⟩,⟨1,_⟩=>ms2_t1 am I hj 3 (gA g l4) (gA f z) b2 U rfl
 clear Q U R S b1 b2 b3 b4 P hj;have a6 (a b:ℕ) (hb:B≤b) (h1:r*(b:ℚ)<a):E 0 0 a
  b*E 1 1 a b+E 0 1 a b*E 1 0 a b=(Nat.card (mE ![2*a,2*b] m):ℂ):=by
  have bJ:b<a:=by exact_mod_cast gC (le_mul_of_one_le_left (hE b) ak) h1
  rw[cN (2*a) (2*b) (ms2_a2 bJ ms2_a5) (Nat.mul_pos ms2_a5 (gA am hb)),ms2_dt];dsimp only[E]
  simp only[↓reduceIte,Fin.isValue,zero_ne_one,one_ne_zero,and_false,and_true,neg_mul,ms2_a3]
 clear_value E;clear cN;let ao:lg:=fX ![C ((2*Z:ℕ):ℂ)*X,C ((2*L:ℕ):ℂ)*X] (n8 m)
 have al (t:ℕ) (ht:1≤t):ao.eval (t:ℂ)=(Nat.card (mE ![2*(Z*t),2*(L*t)] m):ℂ):=by
  have dG:L*t<Z*t:=by exact_mod_cast gC (le_mul_of_one_le_left (hE _) ak) (I.2 t ht).1
  rw[<-oa m (2*(Z*t)) (2*(L*t)) (ms2_a2 dG ms2_a5) (Nat.mul_pos ms2_a5 (Nat.mul_pos I.1 ht))]
  have he:(aeval (t:ℂ)).comp (fX ![C ((2*Z:ℕ):ℂ)*X,C ((2*L:ℕ):ℂ)*X])=
   fX ![((2*(Z*t):ℕ):ℂ),((2*(L*t):ℕ):ℂ)]:=MvPolynomial.algHom_ext fun
   | ⟨0,_⟩=>by rw[AlgHom.comp_apply,da,Fin.zero_eta,ms2_o,da,ms2_o,coe_aeval_eq_eval,cx,ms2_1,
     ms2_3,<-bS,Nat.mul_assoc]
   | ⟨1,_⟩=>by rw[AlgHom.comp_apply,da,Fin.mk_one,ms2_k,ms2_o,da,ms2_k,ms2_o,coe_aeval_eq_eval,
     cx,ms2_1,ms2_3,<-bS,Nat.mul_assoc]
  simpa only[AlgHom.comp_apply,coe_aeval_eq_eval,MvPolynomial.aeval_eq_eval] using gH (· (n8 m))
   he
 have a3:ao≠0:=fun h0=>gn (iG (mG _ m)) (by have u:=(al 1 (ip 1)).symm;rwa[h0,cH] at u)
 have e t (ht:B≤t):E 0 0 (Z*t) (L*t)*E 1 1 (Z*t) (L*t)+E 0 1 (Z*t) (L*t)*E 1 0 (Z*t)
  (L*t)=ao.eval (t:ℂ):=by
  have t1:=gA am ht;rw[a6 _ _ (gA ht (jt t I.1)) (I.2 t t1).1,al t t1]
 rcases ms2_e8 am I (aw 0 0) (aw 1 1) with p1|q1<;>
  rcases ms2_e8 am I (aw 0 1) (aw 1 0) with p2|q2
 · obtain⟨c9,c3,ci,cd,ce,ca,V⟩:=p1;obtain⟨c8,c7,ch,cc,cf,cb,W⟩:=p2
   let l:lf:=c9.aeval (fT ci*fW 0+fT cd*fW 1)*c3.aeval (fT ce*fW 0+fT ca*fW 1)+c8.aeval (fT ch*fW
    0+fT cc*fW 1)*c7.aeval (fT cf*fW 0+fT cb*fW 1)
   have cM:n8 m=l:=gu<|ms2_pj _ r s (gA zero_le_one ak) co B fun a b hb c1 c2=>by
    have bJ:b<a:=by exact_mod_cast gC (le_mul_of_one_le_left (hE b) ak) c1
    dsimp only at V W;rw[ms2_6,ms2_e,oa m (2*a) (2*b) (ms2_a2 bJ ms2_a5)
     (Nat.mul_pos ms2_a5 (gA am hb)),<-a6 a b hb c1,V a b hb c1 c2,W a b hb c1 c2,ms2_7]
   exact hgt ((ph m).1.mp ⟨!![c9,-c8;c7,c3],!![ci,ch;cf,ce],!![cd,cc;cb,ca],fun a b p q=>by
    rw[<-oa m a b p q,cM,ms2_7,ms2_dt];dsimp only[of_apply,cons_val_zero,cons_val_one,
     cons_val_fin_one];rw[eval_neg,ms2_R,sub_neg_eq_add]⟩)
 · exact ms2_e7 am I a3 q2 p1 fun t ht=>(eH _ _).trans (e t ht)
 · exact ms2_e7 am I a3 q1 p2 e
 · obtain⟨_,D,_,T,x,_,d,N,i⟩:=q1;obtain⟨_,_,_,S,_,n,Y,M,j⟩:=q2
   exact ms2_n1 (z:=max B (max T S)) a3 x d (fun t w=>N t (gA (gA (gD _ _) (gE _ _)) w)) i
    (gi ⟨n,Y,fun t w=>M t (gA (gA (gE _ _) (gE _ _)) w),j⟩) fun t w=>e t (gA (gD _ _) w)

end

@[expose] public section

namespace Mathoverflow350445

/-- A strict partition `lam = (lam_0 > ... > lam_{l-1} > 0)` of length `l`. -/
def IsStrictPartition {l : ℕ} (lam : Fin l → ℕ) : Prop :=
  StrictAnti lam ∧ ∀ i : Fin l, 0 < lam i

/-- Membership `(i, j) ∈ S(lam)` in the shifted Young diagram of `lam`:
`i < l` and `i ≤ j < i + lam_i`. -/
def IsShiftedCell {l : ℕ} (lam : Fin l → ℕ) (i j : ℕ) : Prop :=
  ∃ hi : i < l, i ≤ j ∧ j < i + lam ⟨i, hi⟩

/-- Bounded shifted plane partitions `SPP^m(lam)`: arrays `pi : ℕ → ℕ → ℕ` supported on
`S(lam)`, bounded by `m`, and weakly decreasing along rows and columns of `S(lam)`. -/
def ShiftedPlanePartition {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) : Type :=
  { pi : ℕ → ℕ → ℕ //
    (∀ i j : ℕ, ¬ IsShiftedCell lam i j → pi i j = 0) ∧
    (∀ i j : ℕ, IsShiftedCell lam i j → pi i j ≤ m) ∧
    (∀ (i : Fin l) (j₁ j₂ : ℕ),
      i.1 ≤ j₁ → j₁ ≤ j₂ → j₂ < i.1 + lam i → pi i.1 j₂ ≤ pi i.1 j₁) ∧
    (∀ (i₁ i₂ : Fin l) (j : ℕ),
      i₁ ≤ i₂ → i₁.1 ≤ j → j < i₁.1 + lam i₁ → i₂.1 ≤ j → j < i₂.1 + lam i₂ →
        pi i₂.1 j ≤ pi i₁.1 j) }

/-- Membership `(i, j) ∈ D(lam / mu)` in the unshifted skew diagram of `lam / mu`. -/
def IsSkewCell {l : ℕ} (lam mu : Fin l → ℕ) (i j : ℕ) : Prop :=
  ∃ hi : i < l, mu ⟨i, hi⟩ ≤ j ∧ j < lam ⟨i, hi⟩

/-- Bounded skew plane partitions `PP^m(lam / mu)` with entries in `{0, ..., m}`. -/
def SkewPlanePartition {l : ℕ} (lam mu : Fin l → ℕ) (m : ℕ) : Type :=
  { pi : ℕ → ℕ → ℕ //
    (∀ i j : ℕ, ¬ IsSkewCell lam mu i j → pi i j = 0) ∧
    (∀ i j : ℕ, IsSkewCell lam mu i j → pi i j ≤ m) ∧
    (∀ (i : Fin l) (j₁ j₂ : ℕ),
      mu i ≤ j₁ → j₁ ≤ j₂ → j₂ < lam i → pi i.1 j₂ ≤ pi i.1 j₁) ∧
    (∀ (i₁ i₂ : Fin l) (j : ℕ),
      i₁ ≤ i₂ → mu i₁ ≤ j → j < lam i₁ → mu i₂ ≤ j → j < lam i₂ →
        pi i₂.1 j ≤ pi i₁.1 j) }

/-- Bounded ordinary plane partitions `PP^m(lam)` of partition shape `lam`. -/
def PlanePartition {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) : Type :=
  SkewPlanePartition lam (fun _ => 0) m

/-- Generalized integer binomial coefficient `C(n, k)` for `n, k : ℤ`: zero for `k < 0` and
`(∏_{r=0}^{k-1} (n - r)) / k!` for `k ≥ 0`, extending `Nat.choose` to all `n, k : ℤ`. -/
def intBinom (n k : ℤ) : ℤ :=
  if k < 0 then 0
  else (∏ r ∈ Finset.range k.toNat, (n - (r : ℤ))) / (Nat.factorial k.toNat : ℤ)

/-- Generalized binomial polynomial `C(x, k) = (∏_{r=0}^{k-1} (x - r)) / k!` over a field `K`. -/
noncomputable def genBinom {K : Type*} [Field K] (x : K) (k : ℕ) : K :=
  (∏ r ∈ Finset.range k, (x - (r : K))) / (k.factorial : K)

/-- Pfaffian of an even-sized `2n × 2n` matrix over a commutative ring. -/
def pfaffian {R : Type*} [CommRing R] : ∀ {n : ℕ}, Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _ => 1
  | _ + 1, A =>
    ∑ j : Fin _, (-1 : R) ^ j.1 * A 0 j.succ *
      pfaffian (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove))

/-- Padding of `lam : Fin l → ℕ` to even length `2 * ((l + 1) / 2)` by appending `0` when `l` is
odd. -/
def padStrict {l : ℕ} (lam : Fin l → ℕ) (i : Fin (2 * ((l + 1) / 2))) : ℕ :=
  if hi : i.1 < l then lam ⟨i.1, hi⟩ else 0

/-- The Hopkins--Lai `2r × 2r` skew-symmetric matrix `H J H^T` for `#SPP^m(lam)`, where
`r = ⌈l / 2⌉` and `H_{i,k} = C(lam_i - 1 + m + i - k, m + i - k)`. -/
def hopkinsLaiMatrix {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) :
    Matrix (Fin (2 * ((l + 1) / 2))) (Fin (2 * ((l + 1) / 2))) ℤ :=
  let r : ℕ := (l + 1) / 2
  let H : Matrix (Fin (2 * r)) (Fin (m + 2 * r)) ℤ := fun i k =>
    intBinom ((padStrict lam i : ℤ) - 1 + (m : ℤ) + (i : ℤ) - (k : ℤ))
      ((m : ℤ) + (i : ℤ) - (k : ℤ))
  let J : Matrix (Fin (m + 2 * r)) (Fin (m + 2 * r)) ℤ := fun k₁ k₂ =>
    if k₁ < k₂ then 1 else if k₂ < k₁ then -1 else 0
  H * J * H.transpose

/-- Prepending two leading parts `(a, b)` to a strict tail `tau : Fin t → ℕ`. -/
def prependTwo {t : ℕ} (a b : ℕ) (tau : Fin t → ℕ) : Fin (t + 2) → ℕ :=
  Fin.cases a (Fin.cases b tau)

/-- Lower-Hessenberg entry `C(x + k, k) - C(x + k - 2, k - 2)` of the uniform `m = 1`
determinantal formula for `#SPP^1(lam)`. -/
def hessenbergOneEntry (k : ℤ) (x : ℕ) : ℤ :=
  intBinom ((x : ℤ) + k) k - intBinom ((x : ℤ) + k - 2) (k - 2)

/-- Upper index of the explicit `(m + 3) × (m + 3)` pure `Nat.choose` matrix for `#SPP^m(a, b)`. -/
def borderedChooseUpper (m a b : ℕ) (i j : Fin (m + 3)) : ℕ :=
  let r : ℕ := if i.1 = 0 then 1 else if i.1 = 1 then 0 else i.1
  if r = 0 then if 1 ≤ j.1 ∧ j.1 ≤ m + 1 then a + (j.1 - 1) else 0
  else if j.1 = 0 then b + (r - 1) else 0

/-- Lower index of the explicit `(m + 3) × (m + 3)` pure `Nat.choose` matrix for `#SPP^m(a, b)`. -/
def borderedChooseLower (m : ℕ) (i j : Fin (m + 3)) : ℕ :=
  let r : ℕ := if i.1 = 0 then 1 else if i.1 = 1 then 0 else i.1
  if r = 0 then if 1 ≤ j.1 ∧ j.1 ≤ m + 1 then j.1 - 1 else 1
  else if j.1 = 0 then r - 1 else if r ≤ j.1 ∧ 2 ∣ (j.1 - r) then 0 else 1

private lemma pfaffian_eq {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R), pfaffian A = mJ A
  | 0, _ => rfl
  | _ + 1, A => Finset.sum_congr rfl fun j _ => by rw [pfaffian_eq]

private lemma genBinom_eq {K : Type*} [Field K] [CharZero K] (x : K) (k : ℕ) :
    genBinom x k = (lM K k).eval x :=
  (lN k x).symm

/-- **Kreweras's determinantal formula**: for partitions `mu ≤ lam` of length `l`,
`#PP^m(lam / mu) = det(C(lam_i - mu_j + m, i - j + m))`. -/
theorem kreweras_det {l : ℕ} (lam mu : Fin l → ℕ) (m : ℕ)
    (hlam : Antitone lam) (hmu : Antitone mu) (hle : ∀ i : Fin l, mu i ≤ lam i) :
    (Nat.card (SkewPlanePartition lam mu m) : ℤ) =
      Matrix.det fun i j : Fin l =>
        if (i : ℤ) - (j : ℤ) + (m : ℤ) < 0 ∨ (lam i : ℤ) - (mu j : ℤ) < (i : ℤ) - (j : ℤ)
        then 0
        else ((lam i + m - mu j).choose ((i : ℤ) - (j : ℤ) + (m : ℤ)).toNat : ℤ) :=
  mw lam mu m hlam hmu hle

/-- **MacMahon's determinantal formula**: for every partition `lam` of length `l`,
`#PP^m(lam) = det(C(lam_i + m, i - j + m))`. -/
theorem macmahon_det {l : ℕ} (lam : Fin l → ℕ) (m : ℕ) (hlam : Antitone lam) :
    (Nat.card (PlanePartition lam m) : ℤ) =
      Matrix.det fun i j : Fin l =>
        intBinom ((lam i : ℤ) + (m : ℤ)) ((i : ℤ) - (j : ℤ) + (m : ℤ)) :=
  mA lam m hlam

/-- **Stembridge--Hopkins--Lai Pfaffian formula**: for every strict partition `lam` of length `l`
and every `m : ℕ`, `#SPP^m(lam) = Pf(hopkinsLaiMatrix lam m)`. -/
theorem stembridge_hopkins_lai_pfaffian {l : ℕ} (lam : Fin l → ℕ) (m : ℕ)
    (hlam : IsStrictPartition lam) :
    (Nat.card (ShiftedPlanePartition lam m) : ℤ) = pfaffian (hopkinsLaiMatrix lam m) := by
  rw [pfaffian_eq]; exact ni lam m hlam

/-- **Explicit two-row formula**: for `a > b ≥ 1` and `m : ℕ`,
`#SPP^m(a, b) = ∑_{s=0}^m C(a+s, s) C(b+s, s) - ∑_{s=0}^{m-1} C(a+s, s) C(b+s+2, s+2)`. -/
theorem spp_two_row_formula (m a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] m) : ℤ) =
      (∑ s ∈ Finset.range (m + 1), ((a + s).choose s : ℤ) * ((b + s).choose s : ℤ)) -
      (∑ s ∈ Finset.range m, ((a + s).choose s : ℤ) * ((b + s + 2).choose (s + 2) : ℤ)) :=
  nj m a b hab hb

/-- **Exact universal `(lam_0, lam_1)`-separation rank**: for every `m : ℕ` and fixed strict tail
`tau : Fin t → ℕ`, the counting function `(a, b) ↦ #SPP^m(a, b, tau)` on `a > b > tau_0` has exact
separation rank `m + 1` over `ℂ`. -/
theorem spp_separation_rank_exact {t : ℕ} (m : ℕ) (tau : Fin t → ℕ)
    (htau : IsStrictPartition tau) :
    (∃ (f g : Fin (m + 1) → ℕ → ℂ),
      ∀ a b : ℕ, b < a → 0 < b → (∀ i : Fin t, tau i < b) →
        (Nat.card (ShiftedPlanePartition (prependTwo a b tau) m) : ℂ) =
          ∑ r : Fin (m + 1), f r a * g r b) ∧
    (∀ k : ℕ, k < m + 1 →
      ¬ ∃ (f g : Fin k → ℕ → ℂ),
        ∀ a b : ℕ, b < a → 0 < b → (∀ i : Fin t, tau i < b) →
          (Nat.card (ShiftedPlanePartition (prependTwo a b tau) m) : ℂ) =
            ∑ r : Fin k, f r a * g r b) :=
  nw m tau htau

/-- **Uniform `m = 1` lower-Hessenberg determinant**: for every strict partition `lam` of length
`l`, `#SPP^1(lam) = det(C(lam_i + i - j + 1, i - j + 1) - C(lam_i + i - j - 1, i - j - 1))`. -/
theorem spp_height_one_hessenberg_det {l : ℕ} (lam : Fin l → ℕ) (hlam : IsStrictPartition lam) :
    (Nat.card (ShiftedPlanePartition lam 1) : ℤ) =
      Matrix.det fun i j : Fin l => hessenbergOneEntry ((i : ℤ) - (j : ℤ) + 1) (lam i) :=
  nK lam hlam

/-- **Theorem A (Exact row-separated classification)**: for all `l ≥ 1` and `m ≥ 0`, arbitrary
functions `M_{i,j} : ℕ → ℂ` satisfy `#SPP^m(lam) = det(M_{i,j}(lam_i))` for all strict partitions
`lam` of length `l` if and only if `l = 1` or `m ≤ 1`. -/
theorem row_separated_det_iff (l m : ℕ) (hl : 1 ≤ l) :
    (∃ M : Fin l → Fin l → ℕ → ℂ,
      ∀ lam : Fin l → ℕ, IsStrictPartition lam →
        (Nat.card (ShiftedPlanePartition lam m) : ℂ) =
          Matrix.det fun i j : Fin l => M i j (lam i)) ↔
    (l = 1 ∨ m ≤ 1) :=
  nL l m hl

/-- **Height-one `2 × 2` single-binomial formulas**: for all `a > b ≥ 1`, `#SPP^1(a, b)` admits
both a pure unweighted `Nat.choose` `2 × 2` determinant and a unit-slope Kreweras-style `2 × 2`
determinant. -/
theorem spp_height_one_two_row_dets (a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] 1) : ℤ) =
      (!![((2 * a - b + 2).choose 2 : ℤ), ((a - b + 1).choose 1 : ℤ);
          ((2 * a - b).choose 1 : ℤ), ((0 : ℕ).choose 0 : ℤ)]).det ∧
    (Nat.card (ShiftedPlanePartition ![a, b] 1) : ℤ) =
      (!![intBinom (b : ℤ) 2, intBinom ((b : ℤ) + 1) 1;
          intBinom ((b : ℤ) - (a : ℤ) - 1) 1, intBinom 0 0]).det :=
  ⟨nT a b hab hb, nU a b hab hb⟩

/-- **Unit-slope row-separated dichotomy**: an unweighted unit-slope row-separated `2 × 2`
single-binomial determinant `det(C(lam_i + γ_{i,j}, k_{i,j}))` exists over `ℝ` iff `m = 0`. -/
theorem unit_slope_row_separated_two_row_iff (m : ℕ) :
    (∃ (γ : Fin 2 → Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℕ),
      ∀ a b : ℕ, b < a → 0 < b →
        (Nat.card (ShiftedPlanePartition ![a, b] m) : ℝ) =
          Matrix.det fun i j : Fin 2 => genBinom ((![a, b] i : ℝ) + γ i j) (k i j)) ↔
    m = 0 := by
  simp_rw [genBinom_eq]; exact nW m

/-- **Governing cubic of `m = 2`**: `4 X^3 - 117 X^2 + 783 X - 1458` is irreducible over `ℚ`,
satisfies `4 p^3 - 117 p^2 + 783 p - 1458 ≤ -243` for all `p ≤ 9 / 4`, and has three distinct real
roots in `(33 / 10, 34 / 10)`, `(5, 6)`, and `(20, 21)`. -/
theorem governing_cubic_irreducible_and_roots :
    Irreducible (Polynomial.C (4 : ℚ) * Polynomial.X ^ 3 - Polynomial.C 117 * Polynomial.X ^ 2 +
      Polynomial.C 783 * Polynomial.X - Polynomial.C 1458) ∧
    (∀ p : ℝ, p ≤ 9 / 4 → 4 * p ^ 3 - 117 * p ^ 2 + 783 * p - 1458 ≤ -243) ∧
    (∃ p₁ p₂ p₃ : ℝ,
      (33 / 10 < p₁ ∧ p₁ < 34 / 10) ∧ (5 < p₂ ∧ p₂ < 6) ∧ (20 < p₃ ∧ p₃ < 21) ∧
      (∀ p ∈ ({p₁, p₂, p₃} : Finset ℝ), 4 * p ^ 3 - 117 * p ^ 2 + 783 * p - 1458 = 0)) :=
  oK

/-- **Complete complex uniqueness of the `m = 2` slope parameters**: every complex `2 × 2`
polynomial ridge-function determinant for `#SPP^2(a, b)` has two normalized direction slopes
`r₁, r₂ ∈ ℂ` satisfying `r₁ + r₂ = -3` and `4 (r₁ r₂)^3 - 117 (r₁ r₂)^2 + 783 (r₁ r₂) - 1458 = 0`
(which are real whenever all entry directions are real). -/
theorem spp_two_complex_ridge_cubic_classification
    (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℂ)
    (hdet : ∀ a b : ℕ, b < a → 0 < b →
      (Nat.card (ShiftedPlanePartition ![a, b] 2) : ℂ) =
        Matrix.det fun i j : Fin 2 => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = -3 ∧
      4 * (r₁ * r₂) ^ 3 - 117 * (r₁ * r₂) ^ 2 + 783 * (r₁ * r₂) - 1458 = 0 ∧
      ((∀ i j, (α i j).im = 0 ∧ (β i j).im = 0) → r₁.im = 0 ∧ r₂.im = 0) :=
  pd f α β hdet

/-- **Theorem B (Exact complex `2 × 2` ridge and single-binomial classification)**: over `ℂ`,
`#SPP^m(a, b)` admits a `2 × 2` polynomial ridge-function determinant — and equivalently a
complex-weighted `2 × 2` single-binomial determinant `det(c_{i,j} C(α_{i,j} a + β_{i,j} b + γ_{i,j},
k_{i,j}))` — if and only if `m ≤ 2`. -/
theorem spp_two_row_complex_ridge_and_binom_iff (m : ℕ) :
    ((∃ (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℂ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 => (f i j).eval (α i j * (a : ℂ) + β i j * (b : ℂ))) ↔
      m ≤ 2) ∧
    ((∃ (c α β γ : Fin 2 → Fin 2 → ℂ) (k : Fin 2 → Fin 2 → ℕ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              c i j * genBinom (α i j * (a : ℂ) + β i j * (b : ℂ) + γ i j) (k i j)) ↔
      m ≤ 2) := by
  refine ⟨(pg m).1, ?_⟩
  simp_rw [genBinom_eq]; exact (pg m).2

/-- **Theorem C (Exact real-direction `2 × 2` ridge and single-binomial classification)**: with
real linear-form slopes (even allowing complex polynomial coefficients and complex weights/shifts),
`#SPP^m(a, b)` admits a `2 × 2` ridge or single-binomial determinant if and only if `m ≤ 1`. -/
theorem spp_two_row_real_ridge_and_binom_iff (m : ℕ) :
    ((∃ (f : Fin 2 → Fin 2 → Polynomial ℂ) (α β : Fin 2 → Fin 2 → ℝ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              (f i j).eval ((α i j : ℂ) * (a : ℂ) + (β i j : ℂ) * (b : ℂ))) ↔
      m ≤ 1) ∧
    ((∃ (c γ : Fin 2 → Fin 2 → ℂ) (α β : Fin 2 → Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℕ),
        ∀ a b : ℕ, b < a → 0 < b →
          (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
            Matrix.det fun i j : Fin 2 =>
              c i j * genBinom ((α i j : ℂ) * (a : ℂ) + (β i j : ℂ) * (b : ℂ) + γ i j)
                (k i j)) ↔
      m ≤ 1) := by
  refine ⟨(ph m).1, ?_⟩
  simp_rw [genBinom_eq]; exact (ph m).2

/-- **Theorem D (Exact variable-lower-index `ℤ`-affine `2 × 2` single-binomial classification)**:
allowing arbitrary complex weights `c_{i,j} ∈ ℂ` and arbitrary integer-affine upper AND lower
indices `U_{i,j}(a, b), V_{i,j}(a, b)`, a `2 × 2` formula
`#SPP^m(a, b) = det(c_{i,j} C(U_{i,j}(a, b), V_{i,j}(a, b)))` exists if and only if `m ≤ 1`. -/
theorem spp_two_row_affine_int_binom_iff (m : ℕ) :
    (∃ (c : Fin 2 → Fin 2 → ℂ) (ua ub u0 va vb v0 : Fin 2 → Fin 2 → ℤ),
      ∀ a b : ℕ, b < a → 0 < b →
        (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
          Matrix.det fun i j : Fin 2 =>
            c i j * (intBinom (ua i j * (a : ℤ) + ub i j * (b : ℤ) + u0 i j)
              (va i j * (a : ℤ) + vb i j * (b : ℤ) + v0 i j) : ℂ)) ↔
    m ≤ 1 :=
  po m

/-- **Negative resolution of MathOverflow 350445**: there is no universal single-binomial `l × l`
determinantal formula `#SPP^m(lam) = det(c_{i,j} C(U_{i,j}(lam), V_{i,j}(lam)))` with rational (or
even complex) weights and integer-affine upper and lower indices in `lam_0, ..., lam_{l-1}`
valid for all `l, m : ℕ` (already failing for `l = 2` and every `m ≥ 2`). -/
theorem mathoverflow_350445_disproof :
    ¬ ∀ l m : ℕ, 1 ≤ l → 1 ≤ m →
      ∃ (c : Fin l → Fin l → ℚ)
        (u v : Fin l → Fin l → Fin l → ℤ)
        (u₀ v₀ : Fin l → Fin l → ℤ),
        ∀ lam : Fin l → ℕ, IsStrictPartition lam →
          (Nat.card (ShiftedPlanePartition lam m) : ℚ) =
            Matrix.det fun i j : Fin l =>
              c i j * (intBinom ((∑ r : Fin l, u i j r * (lam r : ℤ)) + u₀ i j)
                ((∑ r : Fin l, v i j r * (lam r : ℤ)) + v₀ i j) : ℚ) := by
  intro hall
  obtain ⟨c, u, v, u₀, v₀, hdet⟩ := hall 2 2 (by omega) (by omega)
  have hmem : ∃ (c' : Fin 2 → Fin 2 → ℂ) (ua ub u0 va vb v0 : Fin 2 → Fin 2 → ℤ),
      ∀ a b : ℕ, b < a → 0 < b →
        (Nat.card (ShiftedPlanePartition ![a, b] 2) : ℂ) =
          Matrix.det fun i j : Fin 2 =>
            c' i j * (intBinom (ua i j * (a : ℤ) + ub i j * (b : ℤ) + u0 i j)
              (va i j * (a : ℤ) + vb i j * (b : ℤ) + v0 i j) : ℂ) := by
    refine ⟨fun i j => (c i j : ℂ), fun i j => u i j 0, fun i j => u i j 1, u₀,
      fun i j => v i j 0, fun i j => v i j 1, v₀, fun a b hab hb => ?_⟩
    have hlam : IsStrictPartition (![a, b] : Fin 2 → ℕ) :=
      ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
       fun i => by fin_cases i <;> simp <;> omega⟩
    have hq := congr_arg (Rat.cast (K := ℂ)) (hdet ![a, b] hlam)
    rw [Rat.cast_natCast] at hq
    refine hq.trans ?_
    have hd1 : (Matrix.det fun i j : Fin 2 => c i j * (intBinom
        ((∑ r : Fin 2, u i j r * (![a, b] r : ℤ)) + u₀ i j)
        ((∑ r : Fin 2, v i j r * (![a, b] r : ℤ)) + v₀ i j) : ℚ)) =
        (Matrix.of fun i j : Fin 2 => c i j * (intBinom
        ((∑ r : Fin 2, u i j r * (![a, b] r : ℤ)) + u₀ i j)
        ((∑ r : Fin 2, v i j r * (![a, b] r : ℤ)) + v₀ i j) : ℚ)).det := rfl
    have hd2 : (Matrix.det fun i j : Fin 2 => (c i j : ℂ) * (intBinom
        (u i j 0 * (a : ℤ) + u i j 1 * (b : ℤ) + u₀ i j)
        (v i j 0 * (a : ℤ) + v i j 1 * (b : ℤ) + v₀ i j) : ℂ)) =
        (Matrix.of fun i j : Fin 2 => (c i j : ℂ) * (intBinom
        (u i j 0 * (a : ℤ) + u i j 1 * (b : ℤ) + u₀ i j)
        (v i j 0 * (a : ℤ) + v i j 1 * (b : ℤ) + v₀ i j) : ℂ)).det := rfl
    rw [hd1, hd2, Matrix.det_fin_two, Matrix.det_fin_two]
    push_cast; simp [Matrix.of_apply, Fin.sum_univ_two]
  have hle : 2 ≤ 1 := (spp_two_row_affine_int_binom_iff 2).mp hmem
  omega

/-- **Theorem E (Bordered `(m + 3) × (m + 3)` pure `Nat.choose` determinant)**: for every `m : ℕ`
and `a > b ≥ 1`, `#SPP^m(a, b)` is the determinant of an explicit `(m + 3) × (m + 3)` matrix of
unweighted nonnegative binomial coefficients `Nat.choose`. -/
theorem spp_two_row_bordered_choose_det (m a b : ℕ) (hab : b < a) (hb : 0 < b) :
    (Nat.card (ShiftedPlanePartition ![a, b] m) : ℤ) =
      Matrix.det fun i j : Fin (m + 3) =>
        (((borderedChooseUpper m a b i j).choose (borderedChooseLower m i j) : ℕ) : ℤ) :=
  n1 m a b hab hb

/-- **Sharp bordered dimension lower bound**: any `(K + 1) × (K + 1)` single-row/single-column
bordered representation `#SPP^m(a, b) = det [[0, u(a)^T], [v(b), C]]` over `ℂ` requires
`K ≥ m + 1` (matrix size `≥ m + 2`). -/
theorem spp_two_row_bordered_size_lower_bound (m K : ℕ)
    (u v : Fin K → ℕ → ℂ) (C : Matrix (Fin K) (Fin K) ℂ)
    (hdet : ∀ a b : ℕ, b < a → 0 < b →
      (Nat.card (ShiftedPlanePartition ![a, b] m) : ℂ) =
        Matrix.det (Fin.cases (Fin.cases 0 fun j => u j a)
          fun i => Fin.cases (v i b) fun j => C i j)) :
    m + 1 ≤ K := by
  refine n3 m K u v C fun a b hab hb => (hdet a b hab hb).trans ?_
  refine congr_arg Matrix.det (Matrix.ext fun i j => ?_)
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

/-- **Theorem F (Universal pairwise ridge-function Pfaffian obstruction)**: for every `l ≥ 2` and
every `m : ℕ` with `6 * ((l + 1) / 2) ≤ m + 5` (i.e., `m ≥ 6 ⌈l / 2⌉ - 5`, including every `m ≥ 1`
when `l = 2`), no `2 ⌈l / 2⌉ × 2 ⌈l / 2⌉` skew-symmetric matrix of pairwise complex polynomial
ridge functions `f_{i,j}(α_{i,j} lam_i + β_{i,j} lam_j)` has Pfaffian equal to `#SPP^m(lam)`. -/
theorem no_pairwise_ridge_pfaffian {l m : ℕ} (hl : 2 ≤ l) (hm : 6 * ((l + 1) / 2) ≤ m + 5) :
    ¬ ∃ (f : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → Polynomial ℂ)
        (α β : Fin (2 * ((l + 1) / 2)) → Fin (2 * ((l + 1) / 2)) → ℂ),
        ∀ lam : Fin l → ℕ, IsStrictPartition lam →
          (Nat.card (ShiftedPlanePartition lam m) : ℂ) =
            pfaffian fun i j : Fin (2 * ((l + 1) / 2)) =>
              if i < j then
                (f i j).eval (α i j * (padStrict lam i : ℂ) + β i j * (padStrict lam j : ℂ))
              else if j < i then
                -(f j i).eval (α j i * (padStrict lam j : ℂ) + β j i * (padStrict lam i : ℂ))
              else 0 := by
  rintro ⟨f, α, β, hpf⟩
  exact n7 hl hm f α β fun lam hlam => by
    exact (hpf lam hlam).trans (pfaffian_eq _)

end Mathoverflow350445

end
