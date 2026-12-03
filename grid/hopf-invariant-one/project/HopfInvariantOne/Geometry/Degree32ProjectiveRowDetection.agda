{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveRowDetection where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; true; false; dichotomyBool; true≢false)
import Cubical.Data.Empty
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinSet; card; isFinSet→isSet)
open import Cubical.Data.FinSet.Cardinality using (card↪Inequality')
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.ProjectiveTripleIndex as Positions
import HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion as Product
import HopfInvariantOne.Geometry.Degree32ProjectiveCoefficientRead as Calculation
import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable as T
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as Actual
import HopfInvariantOne.Geometry.Degree32ProjectiveObservation as Detect
import HopfInvariantOne.Geometry.Degree32FiniteBound as Bound
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index

module I = Positions.At 32 using (Index; exponents; locate; located; degree; injective)
module With (basis : I.Index → Calculation.H 32)
  (observe : I.Index → AbGroupHom (Calculation.G 32) Scalars)
  (basis-name : (i : I.Index) (p : Product.degree (I.exponents i) ≡ 32) →
    subst Calculation.H p (Product.P.realize (Product.monomial (I.exponents i))) ≡ basis i)
  (self : ∀ i → observe i .fst (basis i) ≡ true)
  (different : ∀ u i → (i ≡ u → Cubical.Data.Empty.⊥) → observe u .fst (basis i) ≡ false) where
  private
    target : ∀ r → Product.degree (T.probe r .snd) ≡ 32
    target w9-4-2-1 = refl
    target w10-4-2 = refl
    target w10-5-1 = refl
    target w11-4-1 = refl
    target w11-5 = refl
    target w12-3-1 = refl
    target w12-4 = refl
    target w13-2-1 = refl
    target w13-3 = refl
    target w14-2 = refl
    target w15-1 = refl
    target w16 = refl

    named : ∀ e (p : Product.degree e ≡ 32) →
      subst Calculation.H p (Product.P.realize (Product.monomial e)) ≡ basis (I.locate e p)
    named e p = cong realize (Σ≡Prop (λ _ → isSetℕ _ _) (sym (I.located e p))) ∙ basis-name i (I.degree i)
      where
      i = I.locate e p
      realize : (Σ[ x ∈ T.Exponents ] Product.degree x ≡ 32) → Calculation.H 32
      realize (x , q) = subst Calculation.H q (Product.P.realize (Product.monomial x))

  module Row (r : Index) where
    private
      dst = T.probe r .snd
      u = I.locate dst (target r)
    coordinate : AbGroupHom (Calculation.G 32) Scalars
    coordinate = observe u
    monomial-coefficient : ∀ e (p : Product.degree e ≡ 32)
      → coordinate .fst (subst Calculation.H p (Product.P.realize (Product.monomial e))) ≡ T.match-exponents e dst
    monomial-coefficient e p = cong (coordinate .fst) (named e p) ∙ read
      where
      i = I.locate e p
      read : coordinate .fst (basis i) ≡ T.match-exponents e dst
      read with dichotomyBool (T.match-exponents e dst)
      ... | inl hit = cong (λ h → coordinate .fst (basis h))
        (I.injective i u (I.located e p ∙ Positions.match-reflects e dst hit ∙ sym (I.located dst (target r))))
        ∙ self u ∙ sym hit
      ... | inr miss = different u i (λ q → true≢false (sym (Positions.match-equal e dst
          (sym (I.located e p) ∙ cong I.exponents q ∙ I.located dst (target r))) ∙ miss)) ∙ sym miss
    module Read = Calculation.At r coordinate monomial-coefficient using (observation; actual)
    open Read using (observation; actual) public

  module Detection = Detect.From Row.observation Row.actual using (independent; spans)
  open Detection public

  lower : (finite : isFinSet (Actual.G .fst)) → 4096 ≤ card (_ , finite)
  lower finite = subst (_≤ card (_ , finite)) Bound.size (card↪Inequality' Bound.Masks (_ , finite)
    Bound.evaluation (injEmbedding (isFinSet→isSet finite) (λ {x} {y} → independent x y)))
