{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PointedPushoutNull where

-- A specified two-arm nullhomotopy includes the normal-form glue.
-- This constructs an actual full pointed null of the pushout extension;
-- vanishing only on its two vertices is never used as a substitute.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivFromIsContr)
open import Cubical.Foundations.Equiv.Fiberwise using (fiberEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.PointedPushout as P

private variable ℓ : Level

constant-compose : {A B Z : Pointed ℓ} (f : A →∙ B)
  → const∙ B Z ∘∙ f ≡ const∙ A Z
constant-compose f = ΣPathP (refl , sym (rUnit refl))

module Construction {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ) where
  module U = P.Universal f g

  normal-glue : (u : B →∙ Z) (v : C →∙ Z)
    → u ≡ const∙ B Z → v ≡ const∙ C Z → u ∘∙ f ≡ v ∘∙ g
  normal-glue u v left right =
    (cong (_∘∙ f) left ∙ constant-compose f) ∙ sym (cong (_∘∙ g) right ∙ constant-compose g)

  normal-cocone : (u : B →∙ Z) (v : C →∙ Z)
    → u ≡ const∙ B Z → v ≡ const∙ C Z → P.Cocone f g Z
  normal-cocone u v left right = u , v , normal-glue u v left right

  normal-base-point : (a : typ A)
    → (λ i → normal-glue (const∙ B Z) (const∙ C Z) refl refl i .fst a) ≡ refl
  normal-base-point a =
    cong-∙ (λ k → k .fst a) (refl ∙ constant-compose f) (sym (refl ∙ constant-compose g))
    ∙ cong₂ _∙_
      (cong-∙ (λ k → k .fst a) refl (constant-compose f) ∙ sym (rUnit refl))
      (cong sym (cong-∙ (λ k → k .fst a) refl (constant-compose g) ∙ sym (rUnit refl)))
    ∙ sym (rUnit refl)

  normal-base : U.rec Z (normal-cocone (const∙ B Z) (const∙ C Z) refl refl) ≡ const∙ U.P Z
  normal-base = cong (P.raw-to-map f g Z)
    (ΣPathP (refl , ΣPathP (refl , ΣPathP (funExt normal-base-point , refl))))
    ∙ Iso.sec (P.rawMappingIso f g Z) (const∙ U.P Z)

  null-extension : (u : B →∙ Z) (v : C →∙ Z)
    (left : u ≡ const∙ B Z) (right : v ≡ const∙ C Z)
    → U.rec Z (normal-cocone u v left right) ≡ const∙ U.P Z
  null-extension u v left right =
    J (λ u p → (v : C →∙ Z) (q : const∙ C Z ≡ v)
        → U.rec Z (normal-cocone u v (sym p) (sym q)) ≡ const∙ U.P Z)
      (λ v q → J (λ v q → U.rec Z (normal-cocone (const∙ B Z) v refl (sym q)) ≡ const∙ U.P Z)
        normal-base q)
      (sym left) v (sym right)

  null-from-arms : (c : P.Cocone f g Z)
    (left : c .fst ≡ const∙ B Z) (right : c .snd .fst ≡ const∙ C Z)
    → c .snd .snd ≡ normal-glue (c .fst) (c .snd .fst) left right
    → U.rec Z c ≡ const∙ U.P Z
  null-from-arms c left right glue =
    cong (U.rec Z) (ΣPathP (refl , ΣPathP (refl , glue)))
    ∙ null-extension (c .fst) (c .snd .fst) left right

  NullData : P.Cocone f g Z → Type ℓ
  NullData (u , v , h) = Σ[ left ∈ (u ≡ const∙ B Z) ]
    Σ[ right ∈ (v ≡ const∙ C Z) ] (h ≡ normal-glue u v left right)

  null-data→null : (c : P.Cocone f g Z) → NullData c → U.rec Z c ≡ const∙ U.P Z
  null-data→null c (left , right , glue) = null-from-arms c left right glue

  private
    reverse-singleton : {X : Type ℓ} (x : X) → isContr (Σ[ y ∈ X ] (y ≡ x))
    reverse-singleton x = isOfHLevelRetractFromIso 0
      (Σ-cong-iso-snd (λ _ → symIso)) (isContrSingl x)

    Ordered : Type ℓ
    Ordered = Σ[ left ∈ (Σ[ u ∈ (B →∙ Z) ] (u ≡ const∙ B Z)) ]
      Σ[ right ∈ (Σ[ v ∈ (C →∙ Z) ] (v ≡ const∙ C Z)) ]
      Σ[ h ∈ (left .fst ∘∙ f ≡ right .fst ∘∙ g) ]
        (h ≡ normal-glue (left .fst) (right .fst) (left .snd) (right .snd))

    orderIso : Iso (Σ (P.Cocone f g Z) NullData) Ordered
    orderIso .Iso.fun ((u , v , h) , left , right , glue) = (u , left) , (v , right) , h , glue
    orderIso .Iso.inv ((u , left) , (v , right) , h , glue) = (u , v , h) , left , right , glue
    orderIso .Iso.sec _ = refl
    orderIso .Iso.ret _ = refl

    data-total-contractible : isContr (Σ (P.Cocone f g Z) NullData)
    data-total-contractible = isOfHLevelRetractFromIso 0 orderIso
      (isContrΣ (reverse-singleton (const∙ B Z)) λ left →
        isContrΣ (reverse-singleton (const∙ C Z)) λ right →
          reverse-singleton (normal-glue (left .fst) (right .fst) (left .snd) (right .snd)))

    null-total-contractible : isContr
      (Σ[ c ∈ P.Cocone f g Z ] (U.rec Z c ≡ const∙ U.P Z))
    null-total-contractible = isEquiv.equiv-proof
      (isoToIsEquiv (P.mappingIso f g Z)) (const∙ U.P Z)

  -- The normal form is also complete. Its total space is obtained by
  -- contracting the two arm singletons and then the glue singleton.
  -- Fiberwise equivalence proves that the specified extension above,
  -- with exactly its given glue, accounts for every pointed null.
  null-data-equivalence : (c : P.Cocone f g Z)
    → NullData c ≃ (U.rec Z c ≡ const∙ U.P Z)
  null-data-equivalence c = null-data→null c ,
    fiberEquiv NullData (λ c → U.rec Z c ≡ const∙ U.P Z) null-data→null
      (isEquivFromIsContr (λ pair → pair .fst , null-data→null (pair .fst) (pair .snd))
        data-total-contractible null-total-contractible) c

  null-data-iso : (c : P.Cocone f g Z)
    → Iso (NullData c) (U.rec Z c ≡ const∙ U.P Z)
  null-data-iso c = equivToIso (null-data-equivalence c)
