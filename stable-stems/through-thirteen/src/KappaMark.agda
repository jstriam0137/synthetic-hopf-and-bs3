{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaMark where

-- The canonical point of π₁₄ˢ / 2π₁₄ˢ defined by ⟨ε, ν, η, 2⟩.
-- Its fibre is exactly the bracket. A proof of exponent two would
-- therefore select a unique element of the stem itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import KappaConstruction using (Kappa; stable-closed; module Construction)
open import KappaOrbit using (G; orbit)
open import ThirteenOnto using (onto)
import MarkedCoset

private
  module X = GroupStr (snd G)
  double = Torsion.scale G (π'-comm 28 {A = S₊∙ 16}) 2
  module Q = MarkedCoset.For double
  module M = Q.Mark Kappa (λ _ → T.squash₁) (Construction.stable onto) orbit

open Q public using (project) renaming (Quotient to ModTwo)
open M public using (detects) renaming (point to κ₂)

Candidate = Σ[ x ∈ fst G ] Kappa x
ExponentTwo = (u : fst G) → fst double u ≡ X.1g

abstract
  unique : isProp Candidate ≡ ExponentTwo
  unique = hPropExt isPropIsProp (isPropΠ (λ _ → X.is-set _ _))
    (λ same u → T.rec (X.is-set _ _) (λ { (x , m) → GroupTheory.·CancelR G x
      (cong fst (same (fst double u X.· x , stable-closed m u) (x , m)) ∙ sym (X.·IdL x)) })
      (Construction.stable onto))
    (λ two → λ { (x , m) (y , n) → Σ≡Prop (λ _ → T.squash₁)
      (T.rec (X.is-set _ _) (λ { (u , t) → sym (X.·IdL x) ∙ cong (X._· x) (sym (two u)) ∙ t })
        (transport (orbit x m y) n)) })

select : ExponentTwo → Candidate
select two = T.rec (transport (sym unique) two) (λ c → c) (Construction.stable onto)
