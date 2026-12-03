{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.HomologyDescent where

-- The downward half of the finite comparison argument.  A surjection
-- on incoming terms and on the actual next-page quotient lifts cycles.
-- The last lemma then recovers the middle group from its boundaries and
-- its next page when the outgoing differential is zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (imGroup)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Comparison.Homology using (ShortComplex; ChainMap; module Induced)
import HopfInvariantOne.Comparison.KernelImage as KI
import HopfInvariantOne.Comparison.ShortExact as SE

module Construction {ℓ : Level} {source target : ShortComplex ℓ}
  (morphism : ChainMap source target) where
  private
    module S = ShortComplex source
    module T = ShortComplex target
    module A = HopfInvariantOne.Comparison.Homology.Construction source
    module B = HopfInvariantOne.Comparison.Homology.Construction target
    module F = Induced morphism
    module Mg = AbGroupStr (S.Middle .snd)
    module Ng = AbGroupStr (T.Middle .snd)
  open ChainMap morphism

  module IncomingSquare = KI.Square S.Incoming S.Middle T.Incoming T.Middle
    S.incoming T.incoming onIncoming onMiddle incoming-square

  module CycleDiagram = SE.Diagram
    S.Incoming A.Cycles A.Homology
    T.Incoming B.Cycles B.Homology
    A.boundaryHom A.classHom B.boundaryHom B.classHom
    onIncoming F.onCyclesHom F.onHomologyHom
    (λ a → sym (F.boundary-natural a)) (λ x → refl)

  cycles-surjective : isSurjective onIncoming
    → isSurjective F.onHomologyHom → isSurjective F.onCyclesHom
  cycles-surjective = CycleDiagram.surjective-middle
    A.class-surjective B.class-zero→image

  middle-surjective :
    ((y : T.Middle .fst) → T.outgoing .fst y ≡ AbGroupStr.0g (T.Outgoing .snd))
    → isSurjective onIncoming → isSurjective F.onHomologyHom
    → isSurjective onMiddle
  middle-surjective outgoing-zero incoming-surj homology-surj y =
    PT.map (λ (z , p) → z .fst , cong fst p)
      (cycles-surjective incoming-surj homology-surj (y , outgoing-zero y))

  middle-injective :
    ((x : S.Middle .fst) → S.outgoing .fst x ≡ AbGroupStr.0g (S.Outgoing .snd))
    → isInjective IncomingSquare.image-hom
    → isInjective F.onHomologyHom → isInjective onMiddle
  middle-injective outgoing-zero image-inj homology-inj x fx=0 =
    PT.rec (Mg.is-set _ _) on-boundary (A.class-zero→image z class-zero)
    where
    z : A.Cycles .fst
    z = x , outgoing-zero x

    class-zero : A.class z ≡ A.Hg.0g
    class-zero = homology-inj (A.class z)
      (cong B.class (B.cycle≡ fx=0))

    on-boundary : Σ[ a ∈ S.Incoming .fst ] A.boundaryHom .fst a ≡ z
      → x ≡ Mg.0g
    on-boundary (a , da=z) = cong fst
      (image-inj (x , PT.∣ a , cong fst da=z ∣₁)
        (Σ≡Prop (λ _ → PT.squash₁) fx=0))

  middle-equivalence :
    ((x : S.Middle .fst) → S.outgoing .fst x ≡ AbGroupStr.0g (S.Outgoing .snd))
    → ((y : T.Middle .fst) → T.outgoing .fst y ≡ AbGroupStr.0g (T.Outgoing .snd))
    → isInjective IncomingSquare.image-hom
    → isSurjective onIncoming
    → isInjective F.onHomologyHom → isSurjective F.onHomologyHom
    → AbGroupEquiv S.Middle T.Middle
  middle-equivalence source-zero target-zero image-inj incoming-surj homology-inj homology-surj =
    BijectionIsoToGroupEquiv (bijIso onMiddle
      (middle-injective source-zero image-inj homology-inj)
      (middle-surjective target-zero incoming-surj homology-surj))
