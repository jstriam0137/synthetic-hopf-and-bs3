{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxes where

-- First split the suspended wedge. The right axis becomes a map
-- through the left sphere after precomposition by a degree-two map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; Susp^'; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.NineRunExcision using (up; compose; quotient; c-up; cf-up)
open import StemSeven.CircleExponents using (Exponent)
open import ThreeByThree using (send; Period)
open import Cubical.HITs.Wedge using (⋁↪; cofibInl-⋁)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedClasses using (pointed)
open import QuaternionicAxes using (B; Y; b; d; u; other; unit; y-connected)
open import Cubical.HITs.Sn.Degree using (degree)
import RimDegree
import SphericalQuotient

Σ₈ : Type₀ → Pointed₀
Σ₈ A = Susp∙ (Susp^' 7 A)
lift₈ : {A D : Type₀} → (A → D) → Σ₈ A →∙ Σ₈ D
lift₈ f = up 8 f , refl
V = π'Gr 16 (Σ₈ (typ Y))
scale = Torsion.scale V (π'-comm 15 {A = Σ₈ (typ Y)})

open import RimSmash using (identity; constant)

private
  left : S₊ 3 → typ B
  left = P.inl
  right : S₊ 6 → typ B
  right = P.inr
  pr : typ B → S₊ 6
  pr = snd ∘ ⋁↪ {A = S₊∙ 3} {B = S₊∙ 6}

  high : isConnectedFun 8 (up 8 left)
  high = cf-up 8 0 left (λ _ → isConnectedZero _)

  module Split = SphericalQuotient.At 13 (lift₈ left) (sphereConnected 11) high
    (quotient 8 left (isoToEquiv (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6})))
    (up 8 pr) north (λ x → funExt⁻ (sym (sym (compose 8 pr left) ∙ constant 7 (ptSn 6))) x)
    (lift₈ right) (funExt⁻ (sym (compose 8 pr right) ∙ identity 8))

  h = π'∘∙Hom 16 (lift₈ (fst d))
  L = π'∘∙Hom 16 (lift₈ left)
  R = π'∘∙Hom 16 (lift₈ right)

module With (six : Exponent 2 (π'Gr 16 (S₊∙ 11))) (ρ : S₊ 6 → S₊ 6) (weight : degree 6 ρ ≡ pos 2)
  (l : S₊ 6 → S₊ 3)
  (compare : (y : S₊ 6) → fst b (fst other (ρ y)) ≡ fst b (sym (fst unit (l y)))) where

  private
    abstract
      first : (x : π' 17 (S₊∙ 11)) → Period 4 V (fst h (fst L x))
      first x = multiply V (fst h (fst L x)) 2 2 ∙ cong (pos 2 ℤ[ V ]·_) (send {n = 2}
        (compGroupHom L h) x (six x)) ∙ rUnitℤ· V (pos 2)

      second : (x : π' 17 (S₊∙ 14)) → Period 4 V (fst h (fst R x))
      second x = multiply V (fst h (fst R x)) 2 2 ∙ cong (pos 2 ℤ[ V ]·_)
        (sym (homPresℤ· (compGroupHom R h) x (pos 2))
         ∙ cong (fst (compGroupHom R h)) (sym (RimDegree.fourteen ρ weight x))
         ∙ same x) ∙ send {n = 2} (π'∘∙Hom 16 (lift₈ f)) (fst (π'∘∙Hom 16 (lift₈ l)) x) (six _)
        where
        f : S₊ 3 → typ Y
        f y = fst b (sym (fst unit y))
        line : (y : S₊ 6) → fst d (right y) ≡ fst b (fst other y)
        line y = cong (fst b) (cong (fst other y ∙_) (snd unit) ∙ sym (rUnit (fst other y)))
        same : (x : π' 17 (S₊∙ 14)) →
          fst h (fst R (fst (π'∘∙Hom 16 (lift₈ ρ)) x)) ≡
          fst (π'∘∙Hom 16 (lift₈ f)) (fst (π'∘∙Hom 16 (lift₈ l)) x)
        same = S.elim (λ _ → S.isSetPathImplicit) λ z →
          pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
            (cong (_∘ fst z) (cong (up 8 (fst d) ∘_) (sym (compose 8 right ρ))
              ∙ sym (compose 8 (fst d) (right ∘ ρ))
              ∙ cong (up 8) (funExt λ y → line (ρ y) ∙ compare y)
              ∙ compose 8 f l))

  abstract
    bound : (x : π' 17 (Σ₈ (typ B))) → Period 4 V (fst h x)
    bound = Split.kill (compGroupHom h (scale 4)) first second
