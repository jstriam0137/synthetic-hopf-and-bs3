{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorFirstLineClassification where

-- Pass from a one-dimensional first May line to the actual normalized
-- cobar cohomology group. The named h_m is preserved by the equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorProjection as P
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MilnorGenerators as H
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as BH
import HopfInvariantOne.Algebra.FirstLineFilteredDescent as F
import HopfInvariantOne.Algebra.OneDimensionalDetection as D

module FromFirstPage (m : ℕ) where
  private d = P.twoPower m
  module E = May.InDegree.Associated d
  module Use (above : (p : ℕ) → isContr (E.FirstPagePositive (suc (suc p)) 0 .fst))
    (line : AbGroupEquiv AC.Scalars (E.FirstPagePositive 1 0)) where
    private
      module S = F.Construction.Above d above
      module Z = BG.Cohomology d 0
      readLine = GroupEquiv→GroupHom (invGroupEquiv line)
      detect : AbGroupHom Z.Cycles AC.Scalars
      detect = compGroupHom S.leading readLine
      faithful : isInjective detect
      faithful x eq = S.leading-injective x
        (sym (secEq (line .fst) (S.leading .fst x)) ∙ cong (line .fst .fst) eq ∙ IsGroupHom.pres1 (line .snd))
      module B = D.Boolean detect faithful (BH.cycle m) (λ neq → H.h-nonzero m (cong (λ z → z .fst .fst .fst) neq))
      d-zero : (x : BG.N d 0 .fst) → BG.d d 0 .fst x ≡ AbGroupStr.0g (BG.N d 1 .snd)
      d-zero x = kerGroup≡ (BG.discard d 1) (kerGroup≡ (MN.Normalized.tests 1) (H.d₀-zero (x .fst .fst)))
      module Q = D.NoBoundaries (BG.complex d 0) d-zero

    equivalence : AbGroupEquiv AC.Scalars (BG.CohomologyPositive d 0)
    equivalence = compGroupEquiv (invGroupEquiv B.equivalence) Q.equivalence
    sends-one-to-h : equivalence .fst .fst true ≡ BH.class m
    sends-one-to-h = cong (Q.equivalence .fst .fst) B.generator ∙ Q.on-cycle (BH.cycle m)
    sends-zero-to-zero : equivalence .fst .fst false ≡ Z.Hg.0g
    sends-zero-to-zero = IsGroupHom.pres1 (equivalence .snd)
