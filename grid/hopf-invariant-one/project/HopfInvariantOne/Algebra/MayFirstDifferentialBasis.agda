{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFirstDifferentialBasis where

-- On the genuine internally graded normalized May E₁ page, d₁ on
-- every count basis element is exactly the sum of all single-edge
-- splittings, with the target count vectors and all three gradings
-- checked. The independently defined linear cut matrix intertwines d₁
-- on all vectors, not merely on generator classes.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedBasis as B
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigradedFirstBoundary as Calculate
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts
import HopfInvariantOne.Algebra.AtomicCutFamilies as Targets
import HopfInvariantOne.Algebra.CheckedWordSums as Sums

module Construction (d p n : ℕ) where
  private
    k = suc p
    u = suc n
    v = suc u
    module A = May.InDegree.Associated d
    module S = Ordered.Construction d k n
    module T = Ordered.Construction d p u
    sourceGroup = Tri.Construction.Basis.Total d k n
    targetGroup = Tri.Construction.Basis.Total d p u
    source-monomial = Tri.Construction.Basis.basis d k n
    target-monomial = Tri.Construction.Basis.basis d p u
    source-equiv = Tri.Construction.equivalence d k n
    target-equiv = Tri.Construction.equivalence d p u

  terms : S.Checked → List T.Checked
  terms = Targets.InDegree.From.terms d k u

  private
    filtered : T.Checked → A.F.Filtered k v .fst
    filtered z = B.Positive.representative d p v (T.generator z)
    lowerSum : S.Checked → A.F.Filtered k v .fst
    lowerSum c = Cuts.total (A.F.Filtered k v) filtered (terms c)
    raw : AbGroupHom (A.F.Filtered k v) (Full.A v)
    raw .fst x = x .fst .fst .fst
    raw .snd = makeIsGroupHom λ _ _ → refl
    raw-boundary : (c : S.Checked)
      → Full.d u .fst (B.Positive.P.monomial-value d k u (S.generator c .fst)) ≡ lowerSum c .fst .fst .fst
    raw-boundary c = Targets.InDegree.From.boundary d k u c ∙ sym (Sums.hom-total (A.F.Filtered k v) (Full.A v) raw filtered (terms c))
    cycle : T.Checked → A.Cohomology.Cycles k u .fst
    cycle z = T.cochain z , T.closed z
    underlying : AbGroupHom (A.Cohomology.Cycles k u) (A.Gr k v)
    underlying = fst , makeIsGroupHom (λ _ _ → refl)
    sumCycle : S.Checked → A.Cohomology.Cycles k u .fst
    sumCycle c = Cuts.total (A.Cohomology.Cycles k u) cycle (terms c)

  d₁-ordered : (c : S.Checked) → D.InDegree.d₁ d k n .fst (S.class c)
    ≡ Cuts.total (A.FirstPagePositive k u) T.class (terms c)
  d₁-ordered c = cong (A.Cohomology.class k u) (A.Cohomology.cycle≡ k u {y = sumCycle c}
      (Calculate.Construction.step-on-monomial d k u (S.generator c) (lowerSum c) (raw-boundary c)
        ∙ Sums.hom-total (A.F.Filtered k v) (A.Gr k v) (A.Quotient.classHom k v) filtered (terms c)
        ∙ sym (Sums.hom-total (A.Cohomology.Cycles k u) (A.Gr k v) underlying cycle (terms c))))
    ∙ Sums.hom-total (A.Cohomology.Cycles k u) (A.FirstPagePositive k u) (A.Cohomology.classHom k u) cycle (terms c)

  SourceIndex = Tri.Construction.Index d k n
  TargetIndex = Tri.Construction.Index d p u

  private
    sumHom : List T.Checked → AbGroupHom AC.Scalars targetGroup
    sumHom [] = trivGroupHom
    sumHom (z ∷ xs) = addGroupHom AC.Scalars targetGroup (target-monomial (T.numeric z)) (sumHom xs)
    sum-value : (xs : List T.Checked) → sumHom xs .fst true ≡ Cuts.total targetGroup (λ z → target-monomial (T.numeric z) .fst true) xs
    sum-value [] = refl
    sum-value (z ∷ xs) = cong (AbGroupStr._+_ (targetGroup .snd) (target-monomial (T.numeric z) .fst true)) (sum-value xs)

  column : SourceIndex → AbGroupHom AC.Scalars targetGroup
  column i = sumHom (terms (S.canonical i))
  edgeMatrix : AbGroupHom sourceGroup targetGroup
  edgeMatrix = UP.⊕HIT→H-hom SourceIndex (λ _ → AC.Scalars .fst) (λ _ → AC.Scalars .snd) targetGroup column

  on-basis : (a : SourceIndex) → D.InDegree.d₁ d k n .fst (source-equiv .fst .fst (source-monomial a .fst true))
    ≡ target-equiv .fst .fst (column a .fst true)
  on-basis a = cong (D.InDegree.d₁ d k n .fst) (S.on-canonical a) ∙ d₁-ordered (S.canonical a)
    ∙ Sums.sum-cong (A.FirstPagePositive k u) T.class (λ z → target-equiv .fst .fst (target-monomial (T.numeric z) .fst true))
        (λ z → sym (T.on-ordered z)) xs
    ∙ sym (Sums.hom-total targetGroup (A.FirstPagePositive k u) (GroupEquiv→GroupHom target-equiv)
        (λ z → target-monomial (T.numeric z) .fst true) xs)
    ∙ cong (target-equiv .fst .fst) (sym (sum-value xs))
    where xs = terms (S.canonical a)

  intertwines : (x : sourceGroup .fst) → D.InDegree.d₁ d k n .fst (source-equiv .fst .fst x)
    ≡ target-equiv .fst .fst (edgeMatrix .fst x)
  intertwines = Tri.Construction.Basis.hom-agreement d k n (A.FirstPagePositive k u) left right on-scalar
    where
    left = compGroupHom (GroupEquiv→GroupHom source-equiv) (D.InDegree.d₁ d k n)
    right = compGroupHom edgeMatrix (GroupEquiv→GroupHom target-equiv)
    on-scalar : (a : SourceIndex) (b : Cubical.Data.Bool.Base.Bool)
      → left .fst (source-monomial a .fst b) ≡ right .fst (source-monomial a .fst b)
    on-scalar a true = on-basis a
    on-scalar a false = cong (left .fst) (IsGroupHom.pres1 (source-monomial a .snd)) ∙ IsGroupHom.pres1 (left .snd)
      ∙ sym (IsGroupHom.pres1 (right .snd)) ∙ cong (right .fst) (sym (IsGroupHom.pres1 (source-monomial a .snd)))
