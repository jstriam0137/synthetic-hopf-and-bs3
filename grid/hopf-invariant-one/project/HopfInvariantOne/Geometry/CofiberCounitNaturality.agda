{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CofiberCounitNaturality where

-- Coherence lemmas for the actual pointed cofiber.  Nullhomotopies below
-- are paths between pointed maps, including their point-path component.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.CofiberCounit

private
  variable
    ℓ : Level

-- The based path of q and the based square of qf~0 form a contractible
-- fiber once the underlying function q and its entire nullhomotopy H
-- have been fixed.  This is a singleton argument, not proof irrelevance
-- for arbitrary path types.
base-lift-contractible : {X : Type ℓ} {x y z : X}
  (r : x ≡ y) (H : x ≡ z)
  → isContr (Σ[ p ∈ (y ≡ z) ]
      PathP (λ i → H i ≡ z) (r ∙ p) refl)
base-lift-contractible {X = X} {x = x} r H =
  J (λ y r → (z : X) (H : x ≡ z)
      → isContr (Σ[ p ∈ (y ≡ z) ]
          PathP (λ i → H i ≡ z) (r ∙ p) refl))
    (λ z H → J (λ z H → isContr (Σ[ p ∈ (x ≡ z) ]
        PathP (λ i → H i ≡ z) (refl ∙ p) refl)) base H)
    r _ H
  where
  base : isContr (Σ[ p ∈ (x ≡ x) ] (refl ∙ p ≡ refl))
  base = isOfHLevelRetractFromIso 0
    (Σ-cong-iso-snd λ p → compIso
      (equivToIso (compPathlEquiv (lUnit p))) symIso)
    (isContrSingl refl)

PointedCone : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ) → Type ℓ
PointedCone {A = A} {B = B} f P =
  Σ[ q ∈ (B →∙ P) ] (q ∘∙ f ≡ const∙ A P)

forget-pointed-cone : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  → PointedCone f P → ConeData (f .fst) P
forget-pointed-cone f P (q , h) = q .fst , (λ a i → h (~ i) .fst a)

lift-pointed-cone : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  → ConeData (f .fst) P → PointedCone f P
lift-pointed-cone {A = A} f P (q , h) = (q , coherence .fst)
  , λ i → (λ a → h a (~ i)) , coherence .snd i
  where
  coherence = base-lift-contractible (cong q (f .snd)) (sym (h (pt A))) .fst

pointed-cone-ret : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  (c : PointedCone f P)
  → lift-pointed-cone f P (forget-pointed-cone f P c) ≡ c
pointed-cone-ret {A = A} f P (q , h) j =
  (q .fst , coherence j .fst)
  , λ i → h i .fst , coherence j .snd i
  where
  coherence = base-lift-contractible (cong (q .fst) (f .snd))
    (λ i → h i .fst (pt A)) .snd (q .snd , λ i → h i .snd)

pointedConeRawIso : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  → Iso (PointedCone f P) (ConeData (f .fst) P)
Iso.fun (pointedConeRawIso f P) = forget-pointed-cone f P
Iso.inv (pointedConeRawIso f P) = lift-pointed-cone f P
Iso.sec (pointedConeRawIso f P) _ = refl
Iso.ret (pointedConeRawIso f P) = pointed-cone-ret f P

-- This strengthens the earlier raw-cone mapping-out equivalence to the
-- specified pointed mapping type required by audit A.1 and B.1.
pointedConeMappingIso : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  → Iso (PointedCone f P) (cofib∙ (f .fst) →∙ P)
pointedConeMappingIso f P = compIso (pointedConeRawIso f P)
  (cofiberMappingIso (f .fst) P)

-- The forward map is exactly the already accepted extension of the
-- supplied q and supplied nullhomotopy h, not an arbitrary replacement.
pointed-cone-extension : {A B P : Pointed ℓ} (f : A →∙ B)
  (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P)
  → Iso.fun (pointedConeMappingIso f P) (q , h)
    ≡ PointedArrow.specified-extension f q h
pointed-cone-extension f q h = refl

specified-cone-roundtrip : {A B P : Pointed ℓ} (f : A →∙ B)
  (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P)
  → Iso.inv (pointedConeMappingIso f P)
      (PointedArrow.specified-extension f q h) ≡ (q , h)
specified-cone-roundtrip f q h = Iso.ret (pointedConeMappingIso f _) (q , h)

raw-cone-postcompose : {A B P Q : Pointed ℓ} (f : A →∙ B)
  (v : P →∙ Q) → ConeData (f .fst) P → ConeData (f .fst) Q
raw-cone-postcompose f v (q , h) = (v .fst ∘ q)
  , λ a → sym (v .snd) ∙ cong (v .fst) (h a)

-- The displayed formula applies v to the original cone path.  The only
-- correction is the point path of v, with its forced orientation.
pointed-cone-postcompose : {A B P Q : Pointed ℓ} (f : A →∙ B)
  (v : P →∙ Q) → PointedCone f P → PointedCone f Q
pointed-cone-postcompose f v c = lift-pointed-cone f _
  (raw-cone-postcompose f v (forget-pointed-cone f _ c))

postcompose-cone-glue : {A B P Q : Pointed ℓ} (f : A →∙ B)
  (v : P →∙ Q) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P)
  → forget-pointed-cone f Q (pointed-cone-postcompose f v (q , h)) .snd
    ≡ (λ a → sym (v .snd) ∙ cong (v .fst) (λ i → h (~ i) .fst a))
postcompose-cone-glue f v q h = refl

pointed-cone-extension-natural : {A B P Q : Pointed ℓ}
  (f : A →∙ B) (v : P →∙ Q) (c : PointedCone f P)
  → v ∘∙ Iso.fun (pointedConeMappingIso f P) c
    ≡ Iso.fun (pointedConeMappingIso f Q) (pointed-cone-postcompose f v c)
pointed-cone-extension-natural {Q = Q} f v (q , h) =
  sym (cofiber-mapping-sec (f .fst) Q composed)
  ∙ cong (cone-to-map (f .fst) Q) raw-path
  where
  extension = PointedArrow.specified-extension f q h
  composed = v ∘∙ extension

  raw-path : map-to-cone (f .fst) Q composed
    ≡ raw-cone-postcompose f v (forget-pointed-cone f _ (q , h))
  raw-path = ΣPathP (refl , funExt λ a →
    cong (λ p → sym p ∙ cong (v .fst) (λ i → h (~ i) .fst a))
      (sym (lUnit (v .snd))))

-- The normalization in lift-pointed-cone preserves the intended based
-- codomain map.  This verifies the actual pointed field, not just fst.
postcompose-cone-codomain : {A B P Q : Pointed ℓ}
  (f : A →∙ B) (v : P →∙ Q) (c : PointedCone f P)
  → pointed-cone-postcompose f v c .fst ≡ v ∘∙ c .fst
postcompose-cone-codomain {P = P} {Q = Q} f v c =
  sym (PointedArrow.specified-extension-codomain f (post .fst) (post .snd))
  ∙ cong (_∘∙ PointedArrow.quotient f)
      (sym (pointed-cone-extension-natural f v c))
  ∙ ∘∙-assoc v extension (PointedArrow.quotient f)
  ∙ cong (v ∘∙_) (PointedArrow.specified-extension-codomain f (c .fst) (c .snd))
  where
  post = pointed-cone-postcompose f v c
  extension = Iso.fun (pointedConeMappingIso f P) c

-- Source naturality of the actual adjunction, with the point component.
adjoint-precompose : {A B P : Pointed ℓ}
  (q : B →∙ Ω P) (f : A →∙ B)
  → Iso.fun ΩSuspAdjointIso q ∘∙ suspFun∙ (f .fst)
    ≡ Iso.fun ΩSuspAdjointIso (q ∘∙ f)
adjoint-precompose q f = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid a i) → refl })
    , sym (rUnit refl))

adjoint-constant : (A P : Pointed ℓ)
  → Iso.fun ΩSuspAdjointIso (const∙ A (Ω P))
    ≡ const∙ (Susp∙ (typ A)) P
adjoint-constant A P = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

-- Suspension preserves the *complete pointed cone data*.  The fiber
-- equivalence below applies the adjunction to the supplied path h and
-- only adds its specified source-naturality and constant-map paths.
-- Thus the statement includes the glue, rather than only the vertices.
coneSuspensionIso : {A B : Pointed ℓ} (f : A →∙ B) (P : Pointed ℓ)
  → Iso (PointedCone f (Ω P))
      (PointedCone (suspFun∙ (f .fst)) P)
coneSuspensionIso {A = A} f P = Σ-cong-iso ΩSuspAdjointIso
  (λ q → compIso (congIso ΩSuspAdjointIso)
    (compIso (equivToIso (compPathlEquiv (adjoint-precompose q f)))
      (equivToIso (compPathrEquiv (adjoint-constant A P)))))

cone-suspension-map : {A B P : Pointed ℓ} (f : A →∙ B)
  (q : B →∙ Ω P) (h : q ∘∙ f ≡ const∙ A (Ω P))
  → Iso.fun (coneSuspensionIso f P) (q , h) .fst
    ≡ Iso.fun ΩSuspAdjointIso q
cone-suspension-map f q h = refl

cone-suspension-nullhomotopy : {A B P : Pointed ℓ} (f : A →∙ B)
  (q : B →∙ Ω P) (h : q ∘∙ f ≡ const∙ A (Ω P))
  → Iso.fun (coneSuspensionIso f P) (q , h) .snd
    ≡ (adjoint-precompose q f
       ∙ cong (Iso.fun ΩSuspAdjointIso) h) ∙ adjoint-constant A P
cone-suspension-nullhomotopy f q h = refl

-- Mapping-out formulation of suspension preserving pointed cofibers.
-- This is an actual Iso of untruncated mapping types.
cofiberSuspensionMappingIso : {A B : Pointed ℓ}
  (f : A →∙ B) (P : Pointed ℓ)
  → Iso (cofib∙ (f .fst) →∙ Ω P)
      (cofib∙ (suspFun∙ (f .fst) .fst) →∙ P)
cofiberSuspensionMappingIso f P =
  compIso (invIso (pointedConeMappingIso f (Ω P)))
    (compIso (coneSuspensionIso f P)
      (pointedConeMappingIso (suspFun∙ (f .fst)) P))
