{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedCoefficients where

-- Coefficients on the genuine internal-degree-restricted May quotients,
-- and the actual coefficient of the induced differential on a basis class.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.ImageQuotientMap as QuotMap
import HopfInvariantOne.Algebra.MayBigradedBasis as Basis
import HopfInvariantOne.Algebra.MayNormalizedGraded as NG
import HopfInvariantOne.Algebra.MayNormalizedFiltration as NF
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayQuotientCoefficients as QCoeff

module InWeight (d p : ℕ) where
  module At (q : ℕ) where
    module B where
      open Basis.Positive d p q public using
        (Index; index-proof; representative; monomial-class; equivalence; on-basis)
      module P = Basis.Positive.P d p q using (Monomial; monomial-value)
      module W = Basis.Positive.W d p q using (weight)
      module N where
        open Basis.Positive.N d p q public using (coefficient)
        module Coefficient = Basis.Positive.N.Coefficient d p q using
          (coefficient; coefficient-self; coefficient-other)
      module Words = Basis.Positive.Words d p q using (basis)
    module X = Basis.Positive.X d p q using (forget)
    module F = Basis.Positive.F d p q using (Filtered; d)
    module A where
      module Quotient = Basis.Positive.A.Quotient d p q using (class)
      open Basis.Positive.A d p q public using (Gr; lowerInclusion; d)

    square : (x : F.Filtered p q .fst) →
      NG.lowerInclusion (suc p) q .fst (X.forget p .fst x)
      ≡ X.forget (suc p) .fst (A.lowerInclusion (suc p) q .fst x)
    square x = kerGroup≡ (NF.discard (suc p) q) refl

    module Forget = QuotMap.Construction (F.Filtered p q) (F.Filtered (suc p) q)
      (NF.Filtered p q) (NF.Filtered (suc p) q)
      (A.lowerInclusion (suc p) q) (NG.lowerInclusion (suc p) q)
      (X.forget p) (X.forget (suc p)) square

    forget-degree : AbGroupHom (A.Gr (suc p) q) (NG.Gr (suc p) q)
    forget-degree = Forget.hom

    -- Also read a raw monomial without assuming its normalization or
    -- internal degree; exact weight is needed only for the formula below.
    read : B.P.Monomial → AbGroupHom (A.Gr (suc p) q) (CommRing→AbGroup BoolCR)
    read m = compGroupHom forget-degree (B.N.coefficient m)

    on-class : (m : B.P.Monomial) → B.W.weight m ≡ suc p → (x : F.Filtered (suc p) q .fst)
      → read m .fst (A.Quotient.class (suc p) q x)
        ≡ B.N.Coefficient.coefficient m (x .fst .fst .fst)
    on-class m wt x = QCoeff.At.normalized-on-class q p m wt (X.forget (suc p) .fst x)

    coefficient : B.Index → AbGroupHom (A.Gr (suc p) q) (CommRing→AbGroup BoolCR)
    coefficient i = read (i .fst)

    coefficient-on-class : (i : B.Index) (x : F.Filtered (suc p) q .fst)
      → coefficient i .fst (A.Quotient.class (suc p) q x)
        ≡ B.N.Coefficient.coefficient (i .fst) (x .fst .fst .fst)
    coefficient-on-class i = on-class (i .fst) (i .snd .snd .snd)

    diagonal : ∀ i → coefficient i .fst (B.monomial-class i) ≡ true
    diagonal i = coefficient-on-class i (B.representative i) ∙ B.N.Coefficient.coefficient-self (i .fst)

    off-diagonal : ∀ i j → (i ≡ j → ⊥) → coefficient i .fst (B.monomial-class j) ≡ false
    off-diagonal i j different = coefficient-on-class i (B.representative j)
      ∙ B.N.Coefficient.coefficient-other (i .fst) (j .fst) (λ same → different (Σ≡Prop B.index-proof same))

  forget-d : ∀ q (x : At.A.Gr q (suc p) q .fst)
    → At.forget-degree (suc q) .fst (At.A.d q (suc p) q .fst x)
      ≡ NG.d (suc p) q .fst (At.forget-degree q .fst x)
  forget-d q = SQ.elimProp (λ _ → NG.Quotient.Qg.is-set (suc p) (suc q) _ _)
    (λ x → cong (NG.Quotient.class (suc p) (suc q))
      (kerGroup≡ (NF.discard (suc p) (suc q)) (kerGroup≡ (MN.Normalized.tests (suc q)) refl)))

  -- The differential is taken in the actual quotient. The right side is
  -- the existing coefficient of the actual full coface differential.
  differential-coefficient : ∀ q (i : At.B.Index q) (j : At.B.Index (suc q))
    → At.coefficient (suc q) j .fst (At.A.d q (suc p) q .fst (At.B.monomial-class q i))
      ≡ At.B.N.Coefficient.coefficient (suc q) (j .fst)
          (Full.d q .fst (At.B.P.monomial-value q (i .fst)))
  differential-coefficient q i j = At.coefficient-on-class (suc q) j
    (At.F.d q (suc p) q .fst (At.B.representative q i))

  differential-on-word : ∀ q (i : At.B.Index q) (j : At.B.Index (suc q))
    → At.coefficient (suc q) j .fst (At.A.d q (suc p) q .fst
      (At.B.equivalence q .fst .fst (At.B.Words.basis q i .fst true)))
      ≡ At.B.N.Coefficient.coefficient (suc q) (j .fst)
          (Full.d q .fst (At.B.P.monomial-value q (i .fst)))
  differential-on-word q i j =
    cong (λ x → At.coefficient (suc q) j .fst (At.A.d q (suc p) q .fst x)) (At.B.on-basis q i)
    ∙ differential-coefficient q i j
