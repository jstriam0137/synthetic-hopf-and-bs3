{-# OPTIONS --safe --cubical --guardedness #-}
module LowerProjectiveTowers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; module BoolReflection)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-zero; +-suc)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.RPn.Base using (2-EltType₀; Bool*)
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
import SyntheticGeometry.PathProjective as P
import RankOne.CircleDelooping as Circle

dimension : ℕ → ℕ → ℕ
dimension d zero = d
dimension d (suc n) = suc (dimension d n + d)

module Tower {ℓ} (d : ℕ) (B : Type ℓ) (b : B)
  (e : ((b ≡ b) , refl) ≃∙ S₊∙ d) (connected : isConnected 2 B) where
  module Stage = P.Projective B b
  module Limit = Stage.Infinite connected

  coordinates : (n : ℕ) → Stage.coordinates n b ≃ S₊ (dimension d n)
  coordinates zero = e .fst
  coordinates (suc n) = compEquiv
    (isoToEquiv (J.Iso→joinIso (equivToIso (coordinates n)) (equivToIso (e .fst))))
    (joinSphereEquiv∙ (dimension d n) d .fst)

  pointed-coordinates : (n : ℕ) → coordinates n .fst (Stage.coordinate-point n) ≡ ptSn (dimension d n)
  pointed-coordinates zero = e .snd
  pointed-coordinates (suc n) =
    cong (λ v → joinSphereEquiv∙ (dimension d n) d .fst .fst (J.inl v)) (pointed-coordinates n)
    ∙ joinSphereEquiv∙ (dimension d n) d .snd

  sphere-total : (n : ℕ) → Stage.Total n ≃ S₊ (dimension d n)
  sphere-total n = compEquiv (Stage.total-coordinates n) (coordinates n)

  sphere-total-point : (n : ℕ)
    → sphere-total n .fst ((b , Stage.coordinate-point n) , refl) ≡ ptSn (dimension d n)
  sphere-total-point n = cong (coordinates n .fst) (Stage.total-coordinates-point n) ∙ pointed-coordinates n

  sphere-fibres : (n : ℕ) (x : Stage.HP n) → PT.∥ Stage.principal n x ≃ S₊ d ∥₁
  sphere-fibres n x = Tr.rec PT.squash₁
    (λ p → PT.∣ compEquiv (invEquiv (Stage.orbit n x p)) (e .fst) ∣₁)
    (isConnectedPath 1 connected b (Stage.classifier n x) .fst)

real-loops : ((Bool* ≡ Bool*) , refl) ≃∙ S₊∙ 0
real-loops .fst = compEquiv (invEquiv (Σ≡PropEquiv (λ _ → PT.squash₁)))
  (compEquiv (invEquiv BoolReflection.reflectEquiv) notEquiv)
real-loops .snd = cong not (transportRefl false)

real-connected : isConnected 2 2-EltType₀
real-connected .fst = Tr.∣ Bool* ∣ₕ
real-connected .snd = Tr.elim (λ z → isProp→isSet (Tr.isOfHLevelTrunc 2 _ _))
  (λ X → PT.rec (Tr.isOfHLevelTrunc 2 _ _)
    (λ e → cong Tr.∣_∣ₕ (Σ≡Prop (λ _ → PT.squash₁) (ua (invEquiv e)))) (X .snd))

module Real = Tower 0 2-EltType₀ Bool* real-loops real-connected

complex-loops : ((Circle.point ≡ Circle.point) , refl) ≃∙ S₊∙ 1
complex-loops = invEquiv∙ (Circle.circle-loops , Circle.loop-unit)

module Complex = Tower 1 Circle.BU₁ Circle.point complex-loops (isConnectedSubtr 2 1 Circle.simply-connected)

real-dimension : (n : ℕ) → dimension 0 n ≡ n
real-dimension zero = refl
real-dimension (suc n) = cong suc (+-zero (dimension 0 n) ∙ real-dimension n)

complex-dimension : (n : ℕ) → dimension 1 n ≡ suc (n · 2)
complex-dimension zero = refl
complex-dimension (suc n) =
  cong suc (+-suc (dimension 1 n) 0 ∙ cong suc (+-zero (dimension 1 n) ∙ complex-dimension n))

real-total : (n : ℕ) → Real.Stage.Total n ≃ S₊ n
real-total n = subst (λ k → Real.Stage.Total n ≃ S₊ k) (real-dimension n) (Real.sphere-total n)

complex-total : (n : ℕ) → Complex.Stage.Total n ≃ S₊ (suc (n · 2))
complex-total n = subst (λ k → Complex.Stage.Total n ≃ S₊ k) (complex-dimension n) (Complex.sphere-total n)

real-limit = Real.Limit.infinity-pointed
complex-limit = Complex.Limit.infinity-pointed
