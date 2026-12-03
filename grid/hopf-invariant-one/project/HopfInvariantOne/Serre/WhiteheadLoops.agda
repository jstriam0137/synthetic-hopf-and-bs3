{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadLoops where

-- Actual looping compatibility of Whitehead covers.  The equivalence
-- is built from the pinned path-of-truncation equivalence and the
-- actual loop/fiber comparison.  Its projection to ΩA is coherent.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Trunc
import HopfInvariantOne.Serre.ConnectedLifting as Lifting
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.FiberEquivalences as Equivalences
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
open import HopfInvariantOne.Geometry.RelativeLoopShift
  using (loop-fiber-equivalence; loop-fiber-projection)

module Construction {ℓ : Level} (A : Pointed ℓ) (q : ℕ) where

  module W = Whitehead.Construction A
  module L = Whitehead.Construction (Ω A)

  truncation-decoding : L.truncated q ≃∙ Ω (W.truncated (suc q))
  truncation-decoding = isoToEquiv (invIso (Trunc.PathIdTruncIso (suc q))) , refl

  unit-square : ≃∙map truncation-decoding ∘∙ L.truncation-unit q
    ≡ Ω→ (W.truncation-unit (suc q))
  unit-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ p → rUnit (cong (W.truncation-unit (suc q) .fst) p))

  private
    post = Equivalences.post-equivalence (L.truncation-unit q) truncation-decoding
    middle = Equivalences.arrow-path-equivalence
      (≃∙map truncation-decoding ∘∙ L.truncation-unit q)
      (Ω→ (W.truncation-unit (suc q))) unit-square
    loops = loop-fiber-equivalence 1 (W.truncation-unit (suc q))
    module P = Fiber.ArrowPath
      (≃∙map truncation-decoding ∘∙ L.truncation-unit q)
      (Ω→ (W.truncation-unit (suc q))) unit-square

  cover-loop-equivalence : L.Cover q ≃∙ Ω (W.Cover (suc q))
  cover-loop-equivalence = compEquiv∙ (compEquiv∙ post middle) (invEquiv∙ loops)

  loop-cover-equivalence : Ω (W.Cover (suc q)) ≃∙ L.Cover q
  loop-cover-equivalence = invEquiv∙ cover-loop-equivalence

  private
    loop-inverse-projection : Ω→ (W.projection (suc q)) ∘∙ ≃∙map (invEquiv∙ loops)
      ≡ Fiber.projection (Ω→ (W.truncation-unit (suc q)))
    loop-inverse-projection = Equivalences.inverse-projection loops
      (Fiber.projection (Ω→ (W.truncation-unit (suc q))))
      (Ω→ (W.projection (suc q)))
      (loop-fiber-projection 1 (W.truncation-unit (suc q)))

  projection-square : Ω→ (W.projection (suc q)) ∘∙ ≃∙map cover-loop-equivalence
    ≡ L.projection q
  projection-square =
    sym (∘∙-assoc (Ω→ (W.projection (suc q)))
      (≃∙map (invEquiv∙ loops)) (≃∙map middle ∘∙ ≃∙map post))
    ∙ cong (_∘∙ (≃∙map middle ∘∙ ≃∙map post)) loop-inverse-projection
    ∙ sym (∘∙-assoc (Fiber.projection (Ω→ (W.truncation-unit (suc q))))
        (≃∙map middle) (≃∙map post))
    ∙ cong (_∘∙ ≃∙map post) P.projection-square
    ∙ Fiber.post-projection (L.truncation-unit q) (≃∙map truncation-decoding)

  module Maps {ℓX : Level} (X : Pointed ℓX)
    (connected : isConnected (suc q) (typ X)) where

    private
      module Lifts = Lifting.Lifts X q connected (Ω A)
        (λ a → Trunc.∣_∣ₕ {n = suc q} a ≡ Trunc.∣ pt (Ω A) ∣ₕ) refl
        (λ a → isOfHLevelPath' q (Trunc.isOfHLevelTrunc (suc q)) _ _)

      via-cover : Iso (X →∙ Ω (W.Cover (suc q))) (X →∙ Ω A)
      via-cover = compIso (invIso (pre∘∙equiv cover-loop-equivalence))
        (equivToIso Lifts.projection-equivalence)

      inverse-square : L.projection q ∘∙ ≃∙map loop-cover-equivalence
        ≡ Ω→ (W.projection (suc q))
      inverse-square = Equivalences.inverse-projection cover-loop-equivalence
        (Ω→ (W.projection (suc q))) (L.projection q) projection-square

      normalization : (h : X →∙ Ω (W.Cover (suc q)))
        → Iso.fun via-cover h ≡ Ω→ (W.projection (suc q)) ∘∙ h
      normalization h = sym (∘∙-assoc (L.projection q)
        (≃∙map loop-cover-equivalence) h)
        ∙ cong (_∘∙ h) inverse-square

    loop-projection-equivalence : (X →∙ Ω (W.Cover (suc q))) ≃ (X →∙ Ω A)
    loop-projection-equivalence .fst h = Ω→ (W.projection (suc q)) ∘∙ h
    loop-projection-equivalence .snd = subst isEquiv
      (funExt normalization) (isoToIsEquiv via-cover)

    loop-projection-detects : (f g : X →∙ Ω (W.Cover (suc q)))
      → Ω→ (W.projection (suc q)) ∘∙ f
        ≡ Ω→ (W.projection (suc q)) ∘∙ g → f ≡ g
    loop-projection-detects f g = isoFunInjective
      (equivToIso loop-projection-equivalence) f g

module Tower {ℓ : Level} (A : Pointed ℓ) where
  module W = Whitehead.Construction A
  module L = Whitehead.Construction (Ω A)
  module E (q : ℕ) = Construction A q

  step-square : (q : ℕ)
    → Ω→ (W.step (suc q)) ∘∙ ≃∙map (E.cover-loop-equivalence (suc q))
      ≡ ≃∙map (E.cover-loop-equivalence q) ∘∙ L.step q
  step-square q = E.Maps.loop-projection-detects q (L.Cover (suc q))
    (isConnectedSubtr (suc q) 1 (L.cover-connected (suc q))) _ _
    (sym (∘∙-assoc (Ω→ (W.projection (suc q)))
        (Ω→ (W.step (suc q))) (≃∙map (E.cover-loop-equivalence (suc q))))
      ∙ cong (_∘∙ ≃∙map (E.cover-loop-equivalence (suc q)))
        (sym (Ω→∘∙ (W.projection (suc q)) (W.step (suc q)))
          ∙ cong Ω→ (W.projection-step (suc q)))
      ∙ E.projection-square (suc q)
      ∙ sym (L.projection-step q)
      ∙ cong (_∘∙ L.step q) (sym (E.projection-square q))
      ∙ ∘∙-assoc (Ω→ (W.projection (suc q)))
        (≃∙map (E.cover-loop-equivalence q)) (L.step q))
