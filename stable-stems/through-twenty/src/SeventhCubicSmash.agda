{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCubicSmash where

-- Fix the orientation on the triple smash by lifting its external
-- integral cup product through the truncation S¹⁸ → K(ℤ,18).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber; equivToIso; invEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; isoToEquiv)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.HITs.SmashProduct using (_⋀∙_; _⋀→∙_; ⋀≃; SmashAdjIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.RingStructure.CupProduct using (⌣ₖ∙∙; _⌣ₖ_)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; along-equiv; sphere)
import EvenWordSquare
open EvenWordSquare.Words 4 using (S; u)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
import LoopSphereClasses
module Target = LoopSphereClasses.At 16 (isConnectedFunSubtr 20 16 _ (isConnectedσ 17 {A = S₊∙ 18} (sphereConnected 18)))
open Target using (letter)

X = S₊∙ 6
Y = S₊∙ 19
Triple = X ⋀∙ (X ⋀∙ X)
letters : S → S → S → typ Triple
letters x y z = P.inr (x , P.inr (y , z))

private
  chart : Iso (typ Triple) (S₊ 18)
  chart = compIso (equivToIso (⋀≃ (idEquiv _ , refl)
    (isoToEquiv (SphereSmashIso 6 6) , refl))) (SphereSmashIso 6 12)

  atom : X →∙ coHomK-ptd 6
  atom = u , refl

  pair : (X ⋀∙ X) →∙ coHomK-ptd 12
  pair = Iso.inv SmashAdjIso (⌣ₖ∙∙ 6 6) ∘∙ (atom ⋀→∙ atom)
  cup : Triple →∙ coHomK-ptd 18
  cup = Iso.inv SmashAdjIso (⌣ₖ∙∙ 6 12) ∘∙ (atom ⋀→∙ pair)

  Fibre : typ Triple → Type₀
  Fibre w = fiber (Tr.∣_∣ₕ {A = S₊ 18} {n = 20}) (fst cup w)

  abstract
    dimension : Dimension ℓ-zero 18 (typ Triple)
    dimension = along-equiv (invEquiv (isoToEquiv chart)) (sphere 18)
    section : T.∥ ((w : typ Triple) → Fibre w) ∥₁
    section = dimension Fibre (λ w → isConnectedSubtr 19 1 (truncation-unit-connected 20 (fst cup w)))
    rule : (x y z : S) → fst cup (letters x y z) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))
    rule x y z = refl

Agreement : (Triple →∙ Ω Y) → Type₀
Agreement h = (x y z : S) → Target.u (fst h (letters x y z)) ≡ (u x ⌣ₖ (u y ⌣ₖ u z))

private
  module Lifted (v : (w : typ Triple) → Fibre w) where
    t : typ Triple → typ (Ω Y)
    t w = toSusp (S₊∙ 18) (fst (v w))

    pt-t : T.∥ t (pt Triple) ≡ pt (Ω Y) ∥₁
    pt-t = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr 1 17
      (isConnectedPath 18 (isConnectedPath 19 (sphereConnected 19) _ _) _ _)))

    value : (p : t (pt Triple) ≡ pt (Ω Y)) → Agreement (t , p)
    value p x y z = letter _ ∙ snd (v (letters x y z)) ∙ rule x y z

    build : T.∥ Σ[ h ∈ (Triple →∙ Ω Y) ] Agreement h ∥₁
    build = T.map (λ p → (t , p) , value p) pt-t

abstract
  exists : T.∥ Σ[ h ∈ (Triple →∙ Ω Y) ] Agreement h ∥₁
  exists = T.rec T.squash₁ Lifted.build section
