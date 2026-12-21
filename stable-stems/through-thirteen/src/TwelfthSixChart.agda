{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthSixChart where

-- The Whitehead composite spans the entire group. The James image
-- contains all doubles. A single surviving suspension from S⁵
-- therefore forces the full order 240.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using
  (GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.BoundTransfers using (image-precompose; group-extension; image-two-candidates)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.SeventhRange using (projection)
open import LowProducts using (unit-left)
open import SixHopfParity using (module L; I₁₁; id₁₁)
open import SixthTrace using (module W; attaching; trace)
import TwelfthLower
open TwelfthLower.AtSix using (A; B; Y; E₅)
import TwelfthIntegral
import TwelfthFifthKernel
import StemSeven.EtaPre as Pre
import SixJames
import SixHopfParity
import CyclicLanding
open IsGroupHom

private
  module Cy = Chart 239 Y (seventh-stem 2)

abstract
  onto : isSurjective attaching
  onto x = trace x (isContr→isProp TwelfthIntegral.seven (fst TwelfthLower.AtSix.E₆ x) (1π' 19))

generator : fst B
generator = S.∣ W.w ∘∙ projection 2 ∣₂

private
  abstract
    mark : fst attaching (fst (fst (seventh-stem 2)) (1 , tt)) ≡ generator
    mark = cong (fst attaching) (seventh-stem-at-one 2)

  module U = CyclicLanding.At 238 120 refl (seventh-stem 2) attaching onto E₅
    TwelfthFifthKernel.kernel-bound generator mark

  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    H = L.H h 16
    abstract
      hit : (y : fst Y) → isInIm H (pos 2 ℤ[ Y ]· y)
      hit y = T.rec T.squash₁ (λ { (d , hd) → subst (λ u → isInIm H (pos 2 ℤ[ Y ]· u))
          (secEq (fst (Stem.step 7 1)) y)
          (on-source d hd (invEq (fst (Stem.step 7 1)) y)) })
        (SixHopfParity.At.twice h p)
        where
        on-source : (d : π' 11 (S₊∙ 6)) → fst (L.H h 9) d ≡ pos 2 ℤ[ I₁₁ ]· id₁₁ →
          (a : fst (Stem.G 7 1)) → isInIm H (pos 2 ℤ[ Y ]· fst (fst (Stem.step 7 1)) a)
        on-source d hd = S.elim (λ _ → isProp→isSet T.squash₁) λ β →
          let g = Pre.With.At.by β (S₊∙ 11) in
          T.∣ S.map (_∘∙ suspMap 16 β) d , (L.Right.natural 16 9 β h d
            ∙ cong (fst g) hd ∙ homPresℤ· g id₁₁ (pos 2)
            ∙ cong (pos 2 ℤ[ Y ]·_) (unit-left (suspMap 16 β))) ∣₁

    module J = SixHopfParity.At h p
    module Low = L.With h J.D.j (λ _ → refl) 16
    test : U.Test
    test = record { h = H ; hit = hit ; null = Low.annihilate }

  abstract
    exists : T.∥ U.Test ∥₁
    exists = T.map (λ { (h , p) → At.test h p }) SixJames.extension

open U public using (Live; involution)
open U.With exists public
