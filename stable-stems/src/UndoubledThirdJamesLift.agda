{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module UndoubledThirdJamesLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Data.Sigma using (_×_)
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as F
import ThirdJamesBoundary as B
import ThirdJamesKernel as K
import ThirdJamesCollapse as C

project : J.Q.fib →∙ J.stage
project = fst , refl

private
  axis = J.Q.fib→A 4
  to₃ = π'∘∙Hom 4 F.to-three
  read = π'∘∙Hom 4 J.read-word
  realize = π'∘∙Hom 4 J.realize
  triangle : (k : π' 5 J.Q.fib) → fst realize k ≡ fst read (fst axis k)
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ d →
    cong ST.∣_∣₂ (∘∙-assoc J.read-word project d)

kernel-lift : (x : π' 5 J.stage) → fst read x ≡ 1π' 5 →
  PT.∥ Σ[ k ∈ π' 5 J.Q.fib ] (fst axis k ≡ x) × (fst to₃ k ≡ 1π' 5) ∥₁
kernel-lift x null = PT.map (λ { (k , over) → k , over ,
  F.real-zero→three-zero k (triangle k ∙ cong (fst read) over ∙ null) })
  (J.Q.Ker-A→B⊂Im-fib→A 4 x (C.read-zero→collapse-zero x null))

canonical-generator-lift : PT.∥ Σ[ k ∈ π' 5 J.Q.fib ]
  (fst axis k ≡ K.generator) × (fst to₃ k ≡ 1π' 5) ∥₁
canonical-generator-lift = kernel-lift K.generator K.read-generator-zero

PointedLift = Σ[ f ∈ (S₊∙ 5 →∙ J.Q.fib) ]
  (project ∘∙ f ≡ B.third-attaching) × (F.to-three ∘∙ f ≡ const∙ _ _)

-- Unpack representatives together with BOTH pointed homotopies.
pointed-attaching-lift : PT.∥ PointedLift ∥₁
pointed-attaching-lift = PT.rec PT.squash₁ (λ { (k , over , zero) → choose k over zero })
  (kernel-lift ST.∣ B.third-attaching ∣₂ (cong ST.∣_∣₂ B.read-third-null))
  where
  choose : (k : π' 5 J.Q.fib) → fst axis k ≡ ST.∣ B.third-attaching ∣₂ →
    fst to₃ k ≡ 1π' 5 → PT.∥ PointedLift ∥₁
  choose = ST.elim (λ _ → isSetΠ λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
    λ f over zero → PT.map2 (λ p q → f , p , q) (Iso.fun ST.PathIdTrunc₀Iso over)
      (Iso.fun ST.PathIdTrunc₀Iso zero)
