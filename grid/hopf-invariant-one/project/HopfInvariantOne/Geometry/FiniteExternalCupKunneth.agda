{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupKunneth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as C
import HopfInvariantOne.Geometry.FiniteTruncProduct as Choices

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  module Cup = C.At Y R d n p q degree basis
  G = Ring→AbGroup R
  module Over (A : Type₀) where
    coefficients : Type₀
    coefficients = (i : F.Fin n) → coHom (p i) G A
    tuple : F.Fin n → Type₀
    tuple = λ i → A → EM G (p i)
    tensors : ((i : F.Fin n) → tuple i) → A × Y → EM G d
    tensors f z = Cup.Φ .fst (λ i → f i (z .fst)) (z .snd)
    external : coefficients → coHom d G (A × Y)
    external c = ST.map tensors (Choices.choose n tuple c)
    represents : (f : (i : F.Fin n) → tuple i) → external (λ i → ST.∣ f i ∣₂) ≡ ST.∣ tensors f ∣₂
    represents f = cong (ST.map tensors) (Iso.ret (Choices.coordinates n tuple) ST.∣ f ∣₂)
    private
      swap : Iso ((i : F.Fin n) → tuple i) (A → typ (C.Product.P Cup.X))
      Iso.fun swap f x i = f i x
      Iso.inv swap h i x = h x i
      Iso.ret swap _ = refl
      Iso.sec swap _ = refl
      curry : Iso (A → Y → EM G d) (A × Y → EM G d)
      Iso.fun curry f z = f (z .fst) (z .snd)
      Iso.inv curry f a y = f (a , y)
      Iso.ret curry _ = refl
      Iso.sec curry _ = refl
    comparison : isEquiv (Cup.Φ .fst) → coefficients ≃ coHom d G (A × Y)
    comparison Φ-equiv = external , compEquiv (isoToEquiv (invIso (Choices.coordinates n tuple)))
      (isoToEquiv (ST.setTruncIso (compIso swap (compIso
        (codomainIsoDep (λ (_ : A) → equivToIso (Cup.Φ .fst , Φ-equiv))) curry)))) .snd
