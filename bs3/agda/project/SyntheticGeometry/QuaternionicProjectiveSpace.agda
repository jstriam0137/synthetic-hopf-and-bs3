{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.QuaternionicProjectiveSpace where

-- Quaternionic consequences of a supplied pointed loops≃S³ equivalence.
-- The projective spaces, path-torsor bundles and colimit are constructed
-- here. Producing the geometric BS³ and its loop equivalence is separate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp.Base as Susp
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.PathProjective

private
  variable
    ℓ : Level

module Quaternionic (B : Type ℓ) (b₀ : B)
  (quaternions : ((b₀ ≡ b₀) , refl) ≃∙ S₊∙ 3) where

  module Q = Projective B b₀
  open Q public

  coordinate-sphere : (n : ℕ) → coordinates n b₀ ≃ S₊ (3 + n · 4)
  coordinate-sphere zero = quaternions .fst
  coordinate-sphere (suc n) = compEquiv
    (isoToEquiv (J.Iso→joinIso (equivToIso (coordinate-sphere n))
      (equivToIso (quaternions .fst))))
    (compEquiv (isoToEquiv J.join-comm)
      (isoToEquiv (IsoSphereJoin 3 (3 + n · 4))))

  coordinate-sphere-point : (n : ℕ)
    → coordinate-sphere n .fst (coordinate-point n) ≡ ptSn (3 + n · 4)
  coordinate-sphere-point zero = quaternions .snd
  coordinate-sphere-point (suc n) = refl

  sphere-total : (n : ℕ) → Total n ≃ S₊ (3 + n · 4)
  sphere-total n = compEquiv (total-coordinates n) (coordinate-sphere n)

  sphere-total-point : (n : ℕ)
    → sphere-total n .fst ((b₀ , coordinate-point n) , refl)
      ≡ ptSn (3 + n · 4)
  sphere-total-point n = cong (coordinate-sphere n .fst) (total-coordinates-point n)
    ∙ coordinate-sphere-point n

  trivialize : (n : ℕ) (x : HP n) (u : principal n x)
    → (principal n x , u) ≃∙ S₊∙ 3
  trivialize n x u = compEquiv∙ (compPathrEquiv (sym u) , rCancel u) quaternions

  line : HP 1 ≃ S₊ 4
  line = compEquiv line-suspension
    (isoToEquiv (Susp.IsoType→IsoSusp (equivToIso (quaternions .fst))))

  line-point : line .fst (b₀ , coordinate-point 1) ≡ ptSn 4
  line-point = refl

  hopf : S₊ 7 → S₊ 4
  hopf = line .fst ∘ projection 1 ∘ invEq (sphere-total 1)

  hopf-point : hopf (ptSn 7) ≡ ptSn 4
  hopf-point = cong (line .fst ∘ projection 1)
    (cong (invEq (sphere-total 1)) (sym (sphere-total-point 1))
      ∙ retEq (sphere-total 1) ((b₀ , coordinate-point 1) , refl))
    ∙ line-point

  hopf-pointed : S₊∙ 7 →∙ S₊∙ 4
  hopf-pointed = hopf , hopf-point

  hopf-fibre : (y : S₊ 4) → fiber hopf y ≃ principal 1 (invEq line y)
  hopf-fibre y = compEquiv (Σ-cong-equiv-fst (invEquiv (sphere-total 1)))
    (compEquiv
      (Σ-cong-equiv-snd (λ t → invEquiv
        (compEquiv (congEquiv line) (compPathrEquiv (secEq line y)))))
      (projection-fibre 1 (invEq line y)))

  plane : HP 2 ≃ P.Pushout hopf (λ _ → tt)
  plane = compEquiv (Successor.successor 1)
    (P.pushoutEquiv (projection 1) (λ _ → tt) hopf (λ _ → tt)
      (sphere-total 1) line (idEquiv Unit)
      (funExt (λ t → sym (cong (line .fst ∘ projection 1)
        (retEq (sphere-total 1) t)))) refl)

  sphere-fibres : isConnected 2 B → (n : ℕ) (x : HP n)
    → Trunc.∥ fiber (projection n) x ≃ S₊ 3 ∥ 1
  sphere-fibres connected n x = Trunc.map
    (λ u → compEquiv (projection-fibre n x) (trivialize n x u .fst))
    (isConnectedPath 1 connected b₀ (x .fst) .fst)
