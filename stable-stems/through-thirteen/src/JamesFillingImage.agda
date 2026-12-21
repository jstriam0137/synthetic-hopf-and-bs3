{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesFillingImage where

-- The two geometric constructions on S⁵ have a common translation
-- action. Its image is the kernel of the joint James quotient. In
-- particular no choice of nullhomotopy is forced by fixing the two
-- James values, even after imposing the stable value in the binary case.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import EleventhDescent using (A)
open import BinaryJamesFour using (E)
open import JamesFillingAction using (X; Loop; module Adjuncts; module Y; module Quadratic; module Cubic)
open import ElevenResidue using (on-five; exact-five; zero-five; C)
open import ElevenFourthImage using (exact)
import ElevenQuadratic as Q
import ElevenAttaching as R
import TranslationOrbits
open IsGroupHom
open ST using (∣_∣₂)

private
  module Z = GroupStr (snd C)

opaque
  sequence : (x : fst A) → isInIm E x ≡ isInKer on-five x
  sequence x = exact x ∙ hPropExt (Y.is-set _ _) (Z.is-set _ _) (zero-five x) (exact-five x)

private
  point : Loop → fst X
  point r = ∣ Adjuncts.map r ∣₂
  opaque
    represent : (v : fst X) → T.∥ Σ[ r ∈ Loop ] point r ≡ v ∥₁
    represent = ST.elim (λ _ → isProp→isSet T.squash₁)
      λ w → T.∣ Iso.inv Adjuncts.comparison w , cong ∣_∣₂ (Iso.sec Adjuncts.comparison w) ∣₁

  module O = TranslationOrbits.Orbit E on-five sequence point represent

module Second = O.Change Q.With.x Quadratic.move Quadratic.translate
module Third = O.Change R.With.x Cubic.move Cubic.translate
