{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.SimplyConnectedPointedComparison where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.HITs.Truncation.Properties using (propTruncTrunc1Iso)
import Cubical.HITs.PropositionalTruncation as PT

-- The sole obstruction to making a specified homotopy pointed is at
-- the basepoint. Its type is a path between paths in the codomain.
comparison : {X Y : Pointed₀} → isConnected 3 (typ Y) → (f g : X →∙ Y)
  → ((x : typ X) → f .fst x ≡ g .fst x) → PT.∥ f ≡ g ∥₁
comparison {X} {Y} conn f g h = PT.map (λ s → ΣPathP (funExt h , s))
  (Iso.inv propTruncTrunc1Iso (isConnectedPathP 1 {A = λ i → h (pt X) i ≡ pt Y}
    (isConnectedPath 2 conn (g .fst (pt X)) (pt Y)) (f .snd) (g .snd) .fst))
