{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Data.Sigma using (_×_)
import StemSeven.JamesReading as J
import StemSeven.JamesFinite as F
import StemSeven.JamesBoundary as B

import StemSeven.JamesLiftable as C

project : J.Q.fib →∙ J.stage
project = fst , refl

private
  axis = J.Q.fib→A 10
  to₃ = π'∘∙Hom 10 F.to-three
  read = π'∘∙Hom 10 J.read-word
  realize = π'∘∙Hom 10 J.realize
  triangle : (k : π' 11 J.Q.fib) → fst realize k ≡ fst read (fst axis k)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ d →
    cong ST.∣_∣₂ (∘∙-assoc J.read-word project d)

kernel-lift : (x : π' 11 J.stage) → fst read x ≡ 1π' 11 →
  PT.∥ Σ[ k ∈ π' 11 J.Q.fib ] (fst axis k ≡ x) × (fst to₃ k ≡ 1π' 11) ∥₁
kernel-lift x null = PT.map (λ { (k , over) → k , over ,
  F.real-zero→three-zero k (triangle k ∙ cong (fst read) over ∙ null) })
  (J.Q.Ker-A→B⊂Im-fib→A 10 x (C.read-zero→collapse-zero x null))

PointedLift = Σ[ f ∈ (S₊∙ 11 →∙ J.Q.fib) ]
  (project ∘∙ f ≡ B.third-attaching) × (F.to-three ∘∙ f ≡ const∙ _ _)

-- Unpack representatives together with BOTH pointed homotopies.
pointed-attaching-lift : PT.∥ PointedLift ∥₁
pointed-attaching-lift = PT.rec PT.squash₁ (λ { (k , over , zero) → choose k over zero })
  (kernel-lift ST.∣ B.third-attaching ∣₂ (cong ST.∣_∣₂ B.read-third-null))
  where
  choose : (k : π' 11 J.Q.fib) → fst axis k ≡ ST.∣ B.third-attaching ∣₂ →
    fst to₃ k ≡ 1π' 11 → PT.∥ PointedLift ∥₁
  choose = ST.elim (λ _ → isSetΠ λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
    λ f over zero → PT.map2 (λ p q → f , p , q) (Iso.fun ST.PathIdTrunc₀Iso over)
      (Iso.fun ST.PathIdTrunc₀Iso zero)
