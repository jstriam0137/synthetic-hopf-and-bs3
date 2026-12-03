{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularDifferentialMatrix where

-- Matrix equality for the two independently constructed differentials:
-- the actual normalized associated-graded Milnor differential on a
-- rectangle word and the actual normalized squarefree bar-dual
-- differential have equal coefficients in every word of the same
-- positive May weight. Neither differential is defined by transport
-- along the degreewise bounded-polynomial subgroup equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayAssociatedGraded as Gr
import HopfInvariantOne.Algebra.MayCoproductFiltration as Filtered
import HopfInvariantOne.Algebra.MayNormalizedGraded as NG
import HopfInvariantOne.Algebra.MayNormalizedFiltration as NF
import HopfInvariantOne.Algebra.MayNormalizedWeightSlices as NS
import HopfInvariantOne.Algebra.MayNormalizedBasis as NB
import HopfInvariantOne.Algebra.MayQuotientCoefficients as Q
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.RectangularBinaryFactors as Factors
import HopfInvariantOne.Algebra.RectangularPrimitiveSlots as Primitive
import HopfInvariantOne.Algebra.RectangularCofaceLayouts as Layout
import HopfInvariantOne.Algebra.RectangularCofaceMatrix as Matrix
import HopfInvariantOne.Algebra.RectangularBarFaces as BarFaces

module Construction (g b q : ℕ) where
  private
    size = g · b
    module B = CommRingStr (BoolCR .snd)

  level : Words.Construction.N.Word g b q → ℕ
  level w = Factors.Construction.F.sumCosts q g b (Factors.Construction.factors q g b (Words.Construction.At.rows g b q w))

  level-exact : (w : Words.Construction.N.Word g b q) → Q.At.F.W.weight q (Words.Construction.At.encode g b q w) ≡ level w
  level-exact w = Factors.Construction.exact-weight q g b (Words.Construction.At.rows g b q w)

  raw-face : (position : Fin.Fin (suc (suc q))) (w : Words.Construction.N.Word g b q) (v : Words.Construction.N.Word g b (suc q))
    → Q.At.F.W.weight (suc q) (Words.Construction.At.encode g b (suc q) v) ≡ level w
    → Q.At.C.coefficient (suc q) (Words.Construction.At.encode g b (suc q) v) (Full.face q position .fst (Q.At.F.P.monomial-value q (Words.Construction.At.encode g b q w)))
      ≡ Matrix.Matrix.value g b (Layout.layout q position) (Words.Construction.At.rows g b q w) (Words.Construction.At.rows g b (suc q) v)
  raw-face position w v weight = sym (Q.At.on-class (suc q) (level w) (Words.Construction.At.encode g b (suc q) v) weight
      (Filtered.face (level w) q position .fst (Q.At.F.monomial q (level w) (Words.Construction.At.encode g b q w) (≤-reflexive (level-exact w)))))
    ∙ cong (Q.At.read (suc q) (level w) (Words.Construction.At.encode g b (suc q) v) weight .fst) (Primitive.Construction.actual-coface q g b position (Words.Construction.At.rows g b q w))
    ∙ Q.At.on-class (suc q) (level w) (Words.Construction.At.encode g b (suc q) v) weight (Primitive.Construction.filtered q g b position (Words.Construction.At.rows g b q w))
    ∙ Matrix.Actual.polynomial-coefficient q g b position (Words.Construction.At.rows g b q w) (Words.Construction.At.rows g b (suc q) v)

  raw-differential : (w : Words.Construction.N.Word g b q) (v : Words.Construction.N.Word g b (suc q))
    → Q.At.F.W.weight (suc q) (Words.Construction.At.encode g b (suc q) v) ≡ level w
    → Q.At.C.coefficient (suc q) (Words.Construction.At.encode g b (suc q) v) (Full.d q .fst (Q.At.F.P.monomial-value q (Words.Construction.At.encode g b q w)))
      ≡ Dual.Construction.At.coefficient size (suc q) v
          (Dual.Construction.d size q .fst (Dual.Construction.At.basis size q w .fst true))
  raw-differential w v weight = Sum.HomSummation.preserves-sum (Q.At.C.coefficient-hom (suc q) (Words.Construction.At.encode g b (suc q) v)) (suc (suc q))
      (λ position → Full.face q position .fst (Q.At.F.P.monomial-value q (Words.Construction.At.encode g b q w)))
    ∙ Sum.Summation.sum-cong AC.Scalars (suc (suc q)) _ _ (λ position → raw-face position w v weight)
    ∙ cong₂ B._+_ (BarFaces.Construction.unit-zero g b q w v)
      (Sum.Summation.sum-cong AC.Scalars (suc q) _ _ (λ i →
        BarFaces.Construction.later-face g b q i w v
          ∙ sym (BarFaces.Construction.maybe-coordinate g b q
            (Dual.Construction.C.F.tailFace size q i v) w)))
    ∙ B.+IdL _ ∙ sym (Dual.Construction.d-coefficient size q v (Dual.Construction.At.basis size q w .fst true))

  normalized-differential : (p : ℕ) (w : Words.Construction.N.Word g b q) (v : Words.Construction.N.Word g b (suc q))
    (sourceWeight : Q.At.F.W.weight q (Words.Construction.At.encode g b q w) ≡ suc p) (targetWeight : Q.At.F.W.weight (suc q) (Words.Construction.At.encode g b (suc q) v) ≡ suc p)
    → NB.Positive.coefficient p (suc q) (Words.Construction.At.encode g b (suc q) v) .fst
        (NG.d (suc p) q .fst (NS.Positive.monomialClass p q (Words.Construction.At.encode g b q w) (Words.Construction.At.encode-normalized g b q w) sourceWeight))
      ≡ Dual.Construction.At.coefficient size (suc q) v
          (Dual.Construction.d size q .fst (Dual.Construction.At.basis size q w .fst true))
  normalized-differential p w v sourceWeight targetWeight =
    Q.At.normalized-on-class (suc q) p (Words.Construction.At.encode g b (suc q) v) targetWeight
      (NF.d (suc p) q .fst (NS.Positive.monomialFiltered p q (Words.Construction.At.encode g b q w) (Words.Construction.At.encode-normalized g b q w) sourceWeight))
    ∙ raw-differential w v (targetWeight ∙ sym sourceWeight ∙ level-exact w)
