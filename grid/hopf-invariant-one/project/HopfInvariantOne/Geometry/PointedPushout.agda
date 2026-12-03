{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PointedPushout where

-- The actual pinned pushout, with its full pointed mapping property.
-- The compatibility field is a path of pointed maps, retaining the
-- basepoint square; no truncation or homogeneous-target assumption is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)

private
  variable ℓ : Level

-- The remaining based path and its based square form a contractible
-- fiber of path composition once all unpointed data and one basepath
-- are fixed. This is contractibility, not proof irrelevance for paths.
base-filler-contractible : {X : Type ℓ} {x y y' z : X}
  (r : y ≡ y') (h : x ≡ y) (u : x ≡ z)
  → isContr (Σ[ p ∈ (y' ≡ z) ] PathP (λ i → h i ≡ z) u (r ∙ p))
base-filler-contractible {X = X} {x = x} {y' = y'} {z = z} r h u =
  J (λ y h → (r : y ≡ y') →
      isContr (Σ[ p ∈ (y' ≡ z) ] PathP (λ i → h i ≡ z) u (r ∙ p)))
    (λ r → isOfHLevelRetractFromIso 0
      (Σ-cong-iso-snd (λ p → symIso))
      (isEquiv.equiv-proof (snd (compPathlEquiv r)) u)) h r

PointedPushout : {A B C : Pointed ℓ} → (A →∙ B) → (A →∙ C) → Pointed ℓ
PointedPushout {B = B} f g = Pushout (f .fst) (g .fst) , inl (pt B)

Cocone : {A B C : Pointed ℓ} → (A →∙ B) → (A →∙ C) → Pointed ℓ → Type ℓ
Cocone {B = B} {C = C} f g Z =
  Σ[ u ∈ (B →∙ Z) ] Σ[ v ∈ (C →∙ Z) ] (u ∘∙ f ≡ v ∘∙ g)

RawCocone : {A B C : Pointed ℓ} → (A →∙ B) → (A →∙ C) → Pointed ℓ → Type ℓ
RawCocone {A = A} {B = B} {C = C} f g Z =
  Σ[ u ∈ (typ B → typ Z) ] Σ[ v ∈ (typ C → typ Z) ]
    Σ[ h ∈ ((a : typ A) → u (f .fst a) ≡ v (g .fst a)) ] (u (pt B) ≡ pt Z)

forget-cocone : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → Cocone f g Z → RawCocone f g Z
forget-cocone f g Z (u , v , h) = u .fst , v .fst , (λ a i → h i .fst a) , u .snd

lift-cocone : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → RawCocone f g Z → Cocone f g Z
lift-cocone {A = A} f g Z (u , v , h , upt) = (u , upt) , (v , coherence .fst) ,
  (λ i → (λ a → h a i) , coherence .snd i)
  where
  coherence = base-filler-contractible (cong v (g .snd)) (h (pt A))
    (cong u (f .snd) ∙ upt) .fst

cocone-ret : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  (c : Cocone f g Z) → lift-cocone f g Z (forget-cocone f g Z c) ≡ c
cocone-ret {A = A} f g Z (u , v , h) j = u , (v .fst , coherence j .fst) ,
  (λ i → h i .fst , coherence j .snd i)
  where
  coherence = base-filler-contractible (cong (v .fst) (g .snd))
    (λ i → h i .fst (pt A)) (cong (u .fst) (f .snd) ∙ u .snd)
    .snd (v .snd , λ i → h i .snd)

coconeRawIso : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → Iso (Cocone f g Z) (RawCocone f g Z)
coconeRawIso f g Z = iso (forget-cocone f g Z) (lift-cocone f g Z)
  (λ _ → refl) (cocone-ret f g Z)

raw-to-map : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → RawCocone f g Z → PointedPushout f g →∙ Z
raw-to-map f g Z (u , v , h , upt) .fst (inl b) = u b
raw-to-map f g Z (u , v , h , upt) .fst (inr c) = v c
raw-to-map f g Z (u , v , h , upt) .fst (push a i) = h a i
raw-to-map f g Z (u , v , h , upt) .snd = upt

map-to-raw : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → (PointedPushout f g →∙ Z) → RawCocone f g Z
map-to-raw f g Z F = (F .fst ∘ inl) , (F .fst ∘ inr) , (λ a → cong (F .fst) (push a)) , F .snd

rawMappingIso : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → Iso (RawCocone f g Z) (PointedPushout f g →∙ Z)
rawMappingIso f g Z .Iso.fun = raw-to-map f g Z
rawMappingIso f g Z .Iso.inv = map-to-raw f g Z
rawMappingIso f g Z .Iso.sec F = ΣPathP
  ((funExt λ { (inl b) → refl ; (inr c) → refl ; (push a i) → refl }) , refl)
rawMappingIso f g Z .Iso.ret _ = refl

mappingIso : {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) (Z : Pointed ℓ)
  → Iso (Cocone f g Z) (PointedPushout f g →∙ Z)
mappingIso f g Z = compIso (coconeRawIso f g Z) (rawMappingIso f g Z)

module Universal {A B C : Pointed ℓ} (f : A →∙ B) (g : A →∙ C) where
  P = PointedPushout f g

  cocone : Cocone f g P
  cocone = Iso.inv (mappingIso f g P) (idfun∙ P)

  left : B →∙ P
  left = cocone .fst

  right : C →∙ P
  right = cocone .snd .fst

  glue : left ∘∙ f ≡ right ∘∙ g
  glue = cocone .snd .snd

  left-point : (b : typ B) → left .fst b ≡ inl b
  left-point b = refl

  right-point : (c : typ C) → right .fst c ≡ inr c
  right-point c = refl

  glue-point : (a : typ A)
    → Path (left .fst (f .fst a) ≡ right .fst (g .fst a)) (λ i → glue i .fst a) (push a)
  glue-point a = refl

  rec : (Z : Pointed ℓ) → Cocone f g Z → P →∙ Z
  rec Z = Iso.fun (mappingIso f g Z)

  -- This full round trip records both vertex maps, the complete glue
  -- and all pointed fields. It is the universal property before truncation.
  roundtrip : (Z : Pointed ℓ) (c : Cocone f g Z)
    → Iso.inv (mappingIso f g Z) (rec Z c) ≡ c
  roundtrip Z = Iso.ret (mappingIso f g Z)

  rec-glue : (Z : Pointed ℓ) (c : Cocone f g Z) (a : typ A)
    → cong (rec Z c .fst) (push a) ≡ (λ i → c .snd .snd i .fst a)
  rec-glue Z c a = refl
