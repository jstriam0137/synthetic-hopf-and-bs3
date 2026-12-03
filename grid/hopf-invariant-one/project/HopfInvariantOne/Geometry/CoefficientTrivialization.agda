{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CoefficientTrivialization where

-- Audit C.2: local coefficients over a simply connected pointed type.
-- Cubical's connectivity index is shifted by +2: isConnected 3 means
-- simply connected, and a 1-type has h-level 3.  No choice of paths in
-- X, no basis, and no spectral sequence is assumed here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homotopy
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
  using (idGroupEquiv; isPropIsGroupHom)
open import Cubical.Homotopy.Connected

module MapsToTruncated {ℓX ℓY : Level} (n : ℕ)
  (X : Pointed ℓX) (connected : isConnected (suc n) (typ X))
  (Y : Pointed ℓY) (truncated : isOfHLevel (suc n) (typ Y)) where

  module Nullhomotopy (f : X →∙ Y) where
    private
      module Extend = isConnectedPoint n
        {B = λ x → f .fst x ≡ pt Y}
        connected (λ x → isOfHLevelPath' n truncated (f .fst x) (pt Y))
        (pt X , f .snd)

    homotopy : (x : typ X) → f .fst x ≡ pt Y
    homotopy = Extend.elim

    homotopy-base : homotopy (pt X) ≡ f .snd
    homotopy-base = Extend.β

    pointed-homotopy : f ∙∼ const∙ X Y
    pointed-homotopy = homotopy , homotopy-base ∙ rUnit (f .snd)

    pointed-equality : f ≡ const∙ X Y
    pointed-equality = ΣPathP
      (funExt homotopy , ∙∼→∙∼P f (const∙ X Y) pointed-homotopy .snd)

  -- This also certifies that the pointed nullhomotopy is unique up to
  -- all the coherence supplied by a contractible mapping type.
  pointed-maps-contractible : isContr (X →∙ Y)
  pointed-maps-contractible = const∙ X Y ,
    λ f → sym (Nullhomotopy.pointed-equality f)

  pointed-nullhomotopies-contractible : (f : X →∙ Y)
    → isContr (f ≡ const∙ X Y)
  pointed-nullhomotopies-contractible f =
    isContr→isContrPath pointed-maps-contractible f (const∙ X Y)

-- The hSet result is in the pinned library. For abelian groups the
-- structure identity principle identifies paths with group equivalences;
-- the latter form a set, since carriers are sets and preservation is a
-- proposition. This proves the required universe truncation level.
isGroupoidAbGroup : {ℓ : Level} → isGroupoid (AbGroup ℓ)
isGroupoidAbGroup G H = isOfHLevelRespectEquiv 2 (AbGroupPath G H)
  (isOfHLevelΣ 2
    (isOfHLevel≃ 2 (AbGroupStr.is-set (G .snd)) (AbGroupStr.is-set (H .snd)))
    (λ _ → isProp→isSet (isPropIsGroupHom (AbGroup→Group G) (AbGroup→Group H))))

pathToAbGroupEquiv : {ℓ : Level} {G H : AbGroup ℓ}
  → G ≡ H → AbGroupEquiv G H
pathToAbGroupEquiv {G = G} p = subst (AbGroupEquiv G) p idGroupEquiv

pathToAbGroupEquiv-refl : {ℓ : Level} (G : AbGroup ℓ)
  → pathToAbGroupEquiv (refl {x = G}) ≡ idGroupEquiv
pathToAbGroupEquiv-refl G =
  substRefl {B = AbGroupEquiv G} {x = G} idGroupEquiv

module SetCoefficients {ℓX ℓ : Level} (X : Pointed ℓX)
  (simply-connected : isConnected 3 (typ X))
  (F : typ X → hSet ℓ) where

  private
    module Null = MapsToTruncated.Nullhomotopy 2 X simply-connected
      (hSet ℓ , F (pt X)) isGroupoidHSet (F , refl)

  trivializing-path : (x : typ X) → F x ≡ F (pt X)
  trivializing-path = Null.homotopy

  trivializing-path-base : trivializing-path (pt X) ≡ refl
  trivializing-path-base = Null.homotopy-base

  fiber-equivalence : (x : typ X) → F x .fst ≃ F (pt X) .fst
  fiber-equivalence x = pathToEquiv (cong fst (trivializing-path x))

  fiber-equivalence-base : fiber-equivalence (pt X) ≡ idEquiv (F (pt X) .fst)
  fiber-equivalence-base =
    cong (λ p → pathToEquiv (cong fst p)) trivializing-path-base
      ∙ pathToEquivRefl

  family-equality : F ≡ (λ _ → F (pt X))
  family-equality = funExt trivializing-path

  sections-equivalence : ((x : typ X) → F x .fst)
    ≃ (typ X → F (pt X) .fst)
  sections-equivalence = equivΠCod fiber-equivalence

  transport-compatible : {x y : typ X} (p : x ≡ y) (a : F x .fst)
    → fiber-equivalence y .fst (subst (λ z → F z .fst) p a)
      ≡ fiber-equivalence x .fst a
  transport-compatible {x = x} = J
    (λ y p → (a : F x .fst)
      → fiber-equivalence y .fst (subst (λ z → F z .fst) p a)
        ≡ fiber-equivalence x .fst a)
    (λ a → cong (fiber-equivalence x .fst)
      (substRefl {B = λ z → F z .fst} {x = x} a))

module AbGroupCoefficients {ℓX ℓ : Level} (X : Pointed ℓX)
  (simply-connected : isConnected 3 (typ X))
  (F : typ X → AbGroup ℓ) where

  private
    module Null = MapsToTruncated.Nullhomotopy 2 X simply-connected
      (AbGroup ℓ , F (pt X)) isGroupoidAbGroup (F , refl)

  trivializing-path : (x : typ X) → F x ≡ F (pt X)
  trivializing-path = Null.homotopy

  trivializing-path-base : trivializing-path (pt X) ≡ refl
  trivializing-path-base = Null.homotopy-base

  fiber-equivalence : (x : typ X) → AbGroupEquiv (F x) (F (pt X))
  fiber-equivalence x = pathToAbGroupEquiv (trivializing-path x)

  fiber-equivalence-base : fiber-equivalence (pt X) ≡ idGroupEquiv
  fiber-equivalence-base = cong pathToAbGroupEquiv trivializing-path-base
    ∙ pathToAbGroupEquiv-refl (F (pt X))

  family-equality : F ≡ (λ _ → F (pt X))
  family-equality = funExt trivializing-path

  sections-equivalence : ((x : typ X) → F x .fst)
    ≃ (typ X → F (pt X) .fst)
  sections-equivalence = equivΠCod (λ x → fiber-equivalence x .fst)

  transport-compatible : {x y : typ X} (p : x ≡ y) (a : F x .fst)
    → fiber-equivalence y .fst .fst (subst (λ z → F z .fst) p a)
      ≡ fiber-equivalence x .fst .fst a
  transport-compatible {x = x} = J
    (λ y p → (a : F x .fst)
      → fiber-equivalence y .fst .fst (subst (λ z → F z .fst) p a)
        ≡ fiber-equivalence x .fst .fst a)
    (λ a → cong (fiber-equivalence x .fst .fst)
      (substRefl {B = λ z → F z .fst} {x = x} a))

-- A section of a family of propositions over a connected type is
-- determined by its basepoint value. This supplies naturality in maps
-- of coefficient families, including homomorphisms of abelian groups.
module SetCoefficientMap {ℓX ℓF ℓG : Level} (X : Pointed ℓX)
  (simply-connected : isConnected 3 (typ X))
  (F : typ X → hSet ℓF) (G : typ X → hSet ℓG)
  (f : (x : typ X) → F x .fst → G x .fst) where

  private
    module A = SetCoefficients X simply-connected F
    module B = SetCoefficients X simply-connected G

    Commuting : typ X → Type (ℓ-max ℓF ℓG)
    Commuting x = (a : F x .fst)
      → B.fiber-equivalence x .fst (f x a)
        ≡ f (pt X) (A.fiber-equivalence x .fst a)

    commuting-base : Commuting (pt X)
    commuting-base a =
      cong (λ e → e .fst (f (pt X) a)) B.fiber-equivalence-base
      ∙ sym (cong (f (pt X))
        (cong (λ e → e .fst a) A.fiber-equivalence-base))

  map-natural : (x : typ X) (a : F x .fst)
    → B.fiber-equivalence x .fst (f x a)
      ≡ f (pt X) (A.fiber-equivalence x .fst a)
  map-natural = isConnectedPoint.elim 1
    (isConnectedSubtr 2 1 simply-connected)
    (λ x → isPropΠ (λ _ → G (pt X) .snd _ _))
    (pt X , commuting-base)

module AbGroupCoefficientMap {ℓX ℓF ℓG : Level} (X : Pointed ℓX)
  (simply-connected : isConnected 3 (typ X))
  (F : typ X → AbGroup ℓF) (G : typ X → AbGroup ℓG)
  (f : (x : typ X) → AbGroupHom (F x) (G x)) where

  private
    module A = AbGroupCoefficients X simply-connected F
    module B = AbGroupCoefficients X simply-connected G

    Commuting : typ X → Type (ℓ-max ℓF ℓG)
    Commuting x = (a : F x .fst)
      → B.fiber-equivalence x .fst .fst (f x .fst a)
        ≡ f (pt X) .fst (A.fiber-equivalence x .fst .fst a)

    commuting-base : Commuting (pt X)
    commuting-base a =
      cong (λ e → e .fst .fst (f (pt X) .fst a)) B.fiber-equivalence-base
      ∙ sym (cong (f (pt X) .fst)
        (cong (λ e → e .fst .fst a) A.fiber-equivalence-base))

  map-natural : (x : typ X) (a : F x .fst)
    → B.fiber-equivalence x .fst .fst (f x .fst a)
      ≡ f (pt X) .fst (A.fiber-equivalence x .fst .fst a)
  map-natural = isConnectedPoint.elim 1
    (isConnectedSubtr 2 1 simply-connected)
    (λ x → isPropΠ (λ _ → AbGroupStr.is-set (G (pt X) .snd) _ _))
    (pt X , commuting-base)
