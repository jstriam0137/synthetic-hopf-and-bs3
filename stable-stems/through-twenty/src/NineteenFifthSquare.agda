{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFifthSquare where

-- For x : S²⁴ → S⁹, η₈x desuspends to S⁷. Its suspension has
-- zero octonionic coordinate and dies on S¹¹. The joint test on
-- S⁹ places η₈x in the image of W₈, where ν₅ annihilates it.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import StableStems.Range using (module Stem)

private module SixteenEtaSuspended where
  -- The parity character on π₂₈(S¹³) controls the action of η.
  -- On a suspended class the character is zero. Moving η to
  -- the other side and reflecting back down to S¹² gives zero.
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isInjective; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import LowProducts using (η)
  open import SuspensionComposition using (iterate; module Post)
  open import SuspensionThrough using (split)
  open import SixteenLowerPassage using (E₁₂; mono)
  open import SixteenEighthPassage using (E₈)
  open import RhoEtaProduct using (by-eta)
  import RhoEtaCoordinates
  import FifteenTwelfthPassage as Tw
  import SixteenLeftEta as Left
  import SixteenCanonicalLine
  import SixteenEleven
  import IndexedSuspensions as I
  import StableIterate
  import SixteenJamesDescent as J

  private
    module G = GroupStr (snd (Stem.G 16 28))
    abstract
      reflects : isInjective Left.rise
      reflects x t = mono x (SixteenCanonicalLine.mono (fst E₁₂ x)
        (StableIterate.At.mono 33 17 0 refl 28 (fst (iterate 27 11 6) x)
          (sym (I.Classes.unpack 61 45 _ _ (split 27 11 6 28 x)) ∙ t)))

      right : (x : fst Tw.B₁₂) → isInKer by-eta (fst Left.up (fst Tw.E₁₂ x))
      right x = cong (fst by-eta) (sym (I.Classes.unpack 60 45 _ _
        (I.through 15 0 29 (fst Tw.up (fst Tw.E₁₂ x))))) ∙ RhoEtaCoordinates.desuspended x

  abstract
    left : (x : fst Tw.B₁₂) → isInKer Left.post (fst Tw.E₁₂ x)
    left x = reflects (fst Left.post (fst Tw.E₁₂ x))
      (sym (GroupTheory.invInv (Stem.G 16 28) _)
        ∙ cong G.inv (sym (Left.swap (fst Tw.E₁₂ x)) ∙ right x) ∙ GroupTheory.inv1g (Stem.G 16 28))

    kills : (x : π' 24 (S₊∙ 9)) → isInKer (iterate 24 8 2) (fst E₈ (fst J.post x))
    kills x = SixteenEleven.mono _ (Post.natural 23 8 7 (η 5) 4 x
      ∙ left (fst (iterate 23 8 3) x))

open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SixteenJamesDescent using (post; desuspend)
open import SixteenNinthTrace using (module H; invisible; kernel-test)
open import SixteenEighthPassage using (E₈; kernel)
open import SixteenNineSize using (ninth-exponent)

import NuOctonionicKernel
import FifthComposition

private
  module K = NuOctonionicKernel.At 22 using (kills; post)
  e = fst (Stem.step 9 3)
  abstract
    hidden : (x : π' 24 (S₊∙ 9)) → isInKer H.hom (fst E₈ (fst post x))
    hidden x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (fst (compGroupHom E₈ H.hom)) (sym t) ∙ invisible v }) (desuspend x)

abstract
  suspended : (x : π' 24 (S₊∙ 9)) → isInKer E₈ (fst post x)
  suspended x = kernel-test _ (hidden x) (SixteenEtaSuspended.kills x)

  composite : (x : π' 24 (S₊∙ 9)) → isInKer K.post (fst post x)
  composite x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
    cong (fst K.post) (sym t) ∙ K.kills (λ y → T.∣ invEq e y , secEq e y ∣₁) v (ninth-exponent v) })
    (kernel (fst post x) (suspended x))

  kills : (v : S₊∙ 9 →∙ S₊∙ 5) (x : π' 24 (S₊∙ 9)) → isInKer (π'∘∙Hom 23 v) x
  kills v x = FifthComposition.At.kills 23 x (composite x) v
