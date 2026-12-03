{-# OPTIONS --safe --cubical #-}
-- Adapted from jstriam0137/synthetic-hopf-and-bs3
-- commit 76aa58c7d00c08356052c5f954afddee2de15074
-- original source: grid/core/cubical/agda/src/Hopf/Homotopy/SphericalHopfTransport.agda
-- MIT license: see LICENSE in this directory; original notices retained.
-- Changes: namespace/import relocation.
module HopfInvariantOne.Predecessor.SphericalHopfTransport where

-- Pure Cubical consumer retained from the attached strict project.
-- Its local dependency closure has no strict backend.  C151 fresh checking
-- is recorded separately; no choices of all fibre equivalences are added.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation
  using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
open import Cubical.HITs.Susp
open import Cubical.HITs.Join
open import Cubical.HITs.Sn.Base
open import Cubical.HITs.Sn.Multiplication
  using (IsoSphereJoin)

import HopfInvariantOne.Predecessor.ConnectedHSpaceHopf as Original

-- IsoSphereJoin uses suc (p + q).  Retain that expression before the
-- ordinary natural-number transport to the requested sphere dimension.
join-dimension : (n : ℕ) →
  suc (suc n + suc n) ≡ 3 + 2 · n
join-dimension n =
  cong (λ t → suc (suc t)) (+-suc n n)
  ∙ cong (λ t → 3 + t) (sym (·2≡∘diag+ n))

module Transport
  (n : ℕ)
  (A : Pointed ℓ-zero)
  (mul : typ A → typ A → typ A)
  (left-unit : (x : typ A) → mul (pt A) x ≡ x)
  (right-unit : (x : typ A) → mul x (pt A) ≡ x)
  (connected : (x y : typ A) → ∥ x ≡ y ∥₁)
  (source-sphere : typ A ≃ S₊ (suc n)) where

  private
    module H = Original.Unital A mul left-unit right-unit connected

  FibreSphere : Type
  FibreSphere = S₊ (suc n)

  BaseSphere : Type
  BaseSphere = S₊ (2 + n)

  TotalSphere : Type
  TotalSphere = S₊ (3 + 2 · n)

  source-Iso : Iso (typ A) FibreSphere
  source-Iso = equivToIso source-sphere

  suspension-Iso : Iso (Susp (typ A)) BaseSphere
  suspension-Iso = congSuspIso source-Iso

  suspension-equiv : Susp (typ A) ≃ BaseSphere
  suspension-equiv = isoToEquiv suspension-Iso

  suspension-forward : Susp (typ A) → BaseSphere
  suspension-forward = Iso.fun suspension-Iso

  suspension-back : BaseSphere → Susp (typ A)
  suspension-back = Iso.inv suspension-Iso

  suspension-back-equiv : BaseSphere ≃ Susp (typ A)
  suspension-back-equiv = isoToEquiv (invIso suspension-Iso)

  suspension-forward-north : suspension-forward north ≡ north
  suspension-forward-north = refl

  suspension-forward-south : suspension-forward south ≡ south
  suspension-forward-south = refl

  suspension-forward-meridian : (a : typ A) →
    cong suspension-forward (merid a) ≡ merid (source-sphere .fst a)
  suspension-forward-meridian a = refl

  suspension-back-north : suspension-back north ≡ north
  suspension-back-north = refl

  suspension-back-south : suspension-back south ≡ south
  suspension-back-south = refl

  suspension-back-meridian : (a : FibreSphere) →
    cong suspension-back (merid a) ≡ merid (invEq source-sphere a)
  suspension-back-meridian a = refl

  -- This is a pullback of the old family, with its original multiplication
  -- and unit histories.  In particular its values at the two poles compute.
  family : BaseSphere → Type
  family b = H.family (suspension-back b)

  family-readback : family ≡ H.family ∘ suspension-back
  family-readback = refl

  north-fibre : family north ≡ typ A
  north-fibre = refl

  south-fibre : family south ≡ typ A
  south-fibre = refl

  meridian-family : (a : FibreSphere) →
    (λ i → family (merid a i)) ≡ ua (H.μ-eq (invEq source-sphere a))
  meridian-family a = refl

  meridian-transport : (a : FibreSphere) (x : typ A) →
    subst family (merid a) x ≡ mul x (invEq source-sphere a)
  meridian-transport a x =
    H.meridian-transport (invEq source-sphere a) x

  TotalSpace : Type
  TotalSpace = Σ BaseSphere family

  pullback-total-equiv : TotalSpace ≃ H.TotalSpace
  pullback-total-equiv =
    Σ-cong-equiv-fst {B = H.family} suspension-back-equiv

  pullback-total-readback : (z : TotalSpace) →
    pullback-total-equiv .fst z ≡ (suspension-back (fst z) , snd z)
  pullback-total-readback z = refl

  join-native-equiv : join (typ A) (typ A) ≃
    S₊ (suc (suc n + suc n))
  join-native-equiv = compEquiv
    (isoToEquiv (Iso→joinIso source-Iso source-Iso))
    (isoToEquiv (IsoSphereJoin (suc n) (suc n)))

  join-sphere-equiv : join (typ A) (typ A) ≃ TotalSphere
  join-sphere-equiv = compEquiv join-native-equiv
    (pathToEquiv (cong S₊ (join-dimension n)))

  total-space-equiv : TotalSpace ≃ TotalSphere
  total-space-equiv = compEquiv pullback-total-equiv
    (compEquiv H.total-space-equiv join-sphere-equiv)

  total-space-readback : (z : TotalSpace) →
    total-space-equiv .fst z ≡
    join-sphere-equiv .fst
      (H.total-space-equiv .fst
        (suspension-back (fst z) , snd z))
  total-space-readback z = refl

  -- The map is the projection of the actual pulled-back total space,
  -- transported only by the displayed equivalence with the total sphere.
  sphere-map : TotalSphere → BaseSphere
  sphere-map = fst ∘ invEq total-space-equiv

  sphere-map-fibre : (b : BaseSphere) →
    fiber sphere-map b ≃ family b
  sphere-map-fibre b = compEquiv
    (Σ-cong-equiv-fst {B = λ z → fst z ≡ b}
      (invEquiv total-space-equiv))
    (invEquiv (fiberProjEquiv BaseSphere family b))

  north-homotopy-fibre : fiber sphere-map north ≃ typ A
  north-homotopy-fibre = sphere-map-fibre north

  north-sphere-fibre : fiber sphere-map north ≃ FibreSphere
  north-sphere-fibre = compEquiv north-homotopy-fibre source-sphere

  south-homotopy-fibre : fiber sphere-map south ≃ typ A
  south-homotopy-fibre = sphere-map-fibre south

  -- Suspension of the inhabited fibre sphere is path connected.  All
  -- elimination here has proposition-valued output; it selects no
  -- path to each point and no simultaneous fibre trivialization.
  base-north-connected : (b : BaseSphere) → ∥ north ≡ b ∥₁
  base-north-connected =
    suspToPropElim (source-sphere .fst (pt A))
      (λ _ → squash₁) ∣ refl ∣₁

  base-connected : (b c : BaseSphere) → ∥ b ≡ c ∥₁
  base-connected b c = Trunc.rec2 squash₁
    (λ p q → ∣ sym p ∙ q ∣₁)
    (base-north-connected b) (base-north-connected c)

  family-merely-spherical : (b : BaseSphere) →
    ∥ family b ≃ FibreSphere ∥₁
  family-merely-spherical b = Trunc.rec squash₁
    (λ p → ∣ subst (λ c → family c ≃ FibreSphere) p source-sphere ∣₁)
    (base-north-connected b)

  fibres-merely-spherical : (b : BaseSphere) →
    ∥ fiber sphere-map b ≃ FibreSphere ∥₁
  fibres-merely-spherical b = Trunc.rec squash₁
    (λ e → ∣ compEquiv (sphere-map-fibre b) e ∣₁)
    (family-merely-spherical b)

  -- Compare with the exact old join-to-suspension map.  The inverse of a
  -- composite equivalence need not be the literal composite of inverses;
  -- the following paths retain that distinction explicitly.
  private
    old-total : (x : TotalSphere) → H.TotalSpace
    old-total x = pullback-total-equiv .fst (invEq total-space-equiv x)

    old-join : (x : TotalSphere) → join (typ A) (typ A)
    old-join x = H.total-space-equiv .fst (old-total x)

    old-join-readback : (x : TotalSphere) →
      old-join x ≡ invEq join-sphere-equiv x
    old-join-readback x =
      sym (retEq join-sphere-equiv (old-join x))
      ∙ cong (invEq join-sphere-equiv) (secEq total-space-equiv x)

    old-total-readback : (x : TotalSphere) →
      old-total x ≡
      invEq H.total-space-equiv (invEq join-sphere-equiv x)
    old-total-readback x =
      sym (retEq H.total-space-equiv (old-total x))
      ∙ cong (invEq H.total-space-equiv) (old-join-readback x)

  sphere-map-original-back : (x : TotalSphere) →
    suspension-back (sphere-map x) ≡
    H.hopf-map (invEq join-sphere-equiv x)
  sphere-map-original-back x = cong fst (old-total-readback x)

  sphere-map-original : sphere-map ≡
    (λ x → suspension-forward (H.hopf-map (invEq join-sphere-equiv x)))
  sphere-map-original = funExt λ x →
    sym (Iso.sec suspension-Iso (sphere-map x))
    ∙ cong suspension-forward (sphere-map-original-back x)

-- Concrete dimension controls reduce by computation; the construction
-- above remains one theorem in n and in the original unital carrier.
quaternionic-total-dimension : 3 + 2 · 2 ≡ 7
quaternionic-total-dimension = refl

quaternionic-base-dimension : 2 + 2 ≡ 4
quaternionic-base-dimension = refl

octonionic-total-dimension : 3 + 2 · 6 ≡ 15
octonionic-total-dimension = refl

octonionic-base-dimension : 2 + 6 ≡ 8
octonionic-base-dimension = refl
