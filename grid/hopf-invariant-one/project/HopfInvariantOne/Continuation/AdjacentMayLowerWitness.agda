{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentMayLowerWitness where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-suc; +-zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AtomicWordLifts as Words
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Cuts
import HopfInvariantOne.Algebra.AtomicPermanentCycles as Permanent
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicClassCycles as Atomic
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedBasis as Basis
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Continuation.AdjacentMayWords as WordsAt

module At (m : ℕ) where
  private
    module S = WordsAt.At m
    open S using (d; j; low)
    module H = BG.Cohomology d 1
    module A = May.InDegree.Associated d
    module F = May.InDegree.Filtration d
    module R = AbGroupStr (Full.A 2 .snd)
    module L = S.Lower
    module P = Permanent.Construction d 1 1 L.checked (L.boundary-if-uncut refl)
    high : T.Word 1
    high = (1 , j) , tt
    module U = Words.Construction d 3 1 high (+-zero d) refl

  lift : F.Filtered 2 2 .fst
  lift = P.filtered
  closed : BG.d d 2 .fst (lift .fst) ≡ AbGroupStr.0g (BG.N d 3 .snd)
  closed = P.cycle .snd
  leading = P.leading
  -- The only cut of ξ₂^(2ʲ) is ξ₁^(2^(j+1)) in the first
  -- tensor slot followed by ξ₁^(2ʲ) in the second.
  preimage : F.Filtered 3 1 .fst
  preimage = Basis.Positive.representative d 2 1 (Atomic.Construction.generator d 2 0 U.checked)
  raw-boundary : Full.d 1 .fst (preimage .fst .fst .fst) ≡ lift .fst .fst .fst
  raw-boundary = cong (Full.d 1 .fst) U.raw ∙ Cuts.boundary 1 high
    ∙ R.+IdR _ ∙ cong (λ k → T.poly 2 ((0 , k) , (0 , j) , tt)) (+-suc j 0 ∙ cong suc (+-zero j))
    ∙ sym L.raw
  boundary : BG.d d 1 .fst (preimage .fst) ≡ lift .fst
  boundary = kerGroup≡ (BG.discard d 2) (kerGroup≡ (MN.Normalized.tests 2) raw-boundary)
  class-zero : H.class P.cycle ≡ H.Hg.0g
  class-zero = H.image→class-zero P.cycle PT.∣ preimage .fst , H.cycle≡ boundary ∣₁
