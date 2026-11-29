{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.PoleFrames where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.TruncatedMaps using (inclusion-fiber)

module Section {ℓB ℓV ℓQ : Level} {B : Type ℓB}
  (V : B → Type ℓV) (pole : (b : B) → V b)
  (Q : (b : B) → V b → Type ℓQ)
  (connected : (b : B) → isConnected 3 (V b)) where
  Source : Type (ℓ-max ℓB ℓQ)
  Source = Σ[ b ∈ B ] Q b (pole b)
  Target : Type (ℓ-max ℓB (ℓ-max ℓV ℓQ))
  Target = Σ[ b ∈ B ] Σ (V b) (Q b)
  include : Source → Target
  include (b , q) = b , pole b , q
  abstract
    include-connected : isConnectedFun 2 include
    include-connected = FunConnected→TotalFunConnected (λ b → (pole b ,_)) 2
      (λ b → λ { (v , q) → isConnectedRetractFromIso 2
        (equivToIso (inclusion-fiber (Q b) (pole b) v q))
        (isConnectedPath 2 (connected b) (pole b) v) })
