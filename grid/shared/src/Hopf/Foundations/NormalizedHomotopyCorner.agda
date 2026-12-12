{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedHomotopyCorner where

-- Turn a homotopy along a program path into the boundary square used
-- by the next native cell. The sliding corner is the retained actual
-- pointwise concatenation filler, including every normalization face.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.NormalizedKan as Kan

private
  variable ℓX ℓS ℓT ℓB : Level

module Structure {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) where
  module N = Kan.Structure unit constant

  corner : {a b c d : N.Map} (first : a ≡ b) (local : b ≡ c)
    (lower : a ≡ d) (upper : c ≡ d)
    (homotopy : PathP (λ k → first k ≡ upper (~ k)) lower local) →
    PathP (λ i → lower i ≡ upper i) (N.concatenate first local) refl
  corner first local lower upper homotopy i j = outS
    (N.compose {φ = i ∨ ~ i ∨ j ∨ ~ j}
      (λ k → λ { (j = i0) → lower i
                 ; (j = i1) → N.concatenateFill local upper (i ∧ k) (i ∨ k)
                 ; (i = i0) → N.concatenateFill first local k j
                 ; (i = i1) → upper (~ j ∨ k) })
      (inS (homotopy j i)))

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (pre : S → T) (constant : X → B) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  natural : {a b c d : Before.N.Map} (first : a ≡ b) (local : b ≡ c)
    (lower : a ≡ d) (upper : c ≡ d)
    (homotopy : PathP (λ k → first k ≡ upper (~ k)) lower local) →
    (λ i j → P.map (Before.corner first local lower upper homotopy i j))
      ≡ After.corner (cong P.map first) (cong P.map local)
          (cong P.map lower) (cong P.map upper) (λ k i → P.map (homotopy k i))
  natural first local lower upper homotopy = refl
