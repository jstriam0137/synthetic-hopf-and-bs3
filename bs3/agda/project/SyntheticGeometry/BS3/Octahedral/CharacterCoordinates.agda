{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.CharacterCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C
import SyntheticGeometry.BS3.Octahedral.OrbitCharacterSpan as O

module Diagram {ℓJ ℓU ℓV ℓL ℓT : Level}
  (J : Group ℓJ) (U : Group ℓU) (V : Group ℓV) (L : Group ℓL) (T : Group ℓT)
  (ju : GroupHom J U) (jv : GroupHom J V)
  (lu : GroupHom U L) (lv : GroupHom V L)
  (ru : GroupHom U T) (rv : GroupHom V T) where

  -- Coordinates carry the six actual comparison squares. Isomorphisms
  -- of the five groups alone do not identify the geometric diagram.
  record Coordinates : Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV (ℓ-max ℓL ℓT)))) where
    field
      j-iso : GroupIso J S.Common
      u-iso : GroupIso U S.Q16
      v-iso : GroupIso V S.Dic3
      l-iso : GroupIso L C.sign-group
      t-iso : GroupIso T B.binary-octahedral-group
      ju-square : (x : fst J)
        → Iso.fun (fst u-iso) (fst ju x) ≡ fst S.common-q16 (Iso.fun (fst j-iso) x)
      jv-square : (x : fst J)
        → Iso.fun (fst v-iso) (fst jv x) ≡ fst S.common-dic3 (Iso.fun (fst j-iso) x)
      lu-square : (x : fst U)
        → Iso.fun (fst l-iso) (fst lu x) ≡ fst C.axial-character (Iso.fun (fst u-iso) x)
      lv-square : (x : fst V)
        → Iso.fun (fst l-iso) (fst lv x) ≡ fst C.diagonal-character (Iso.fun (fst v-iso) x)
      ru-square : (x : fst U)
        → Iso.fun (fst t-iso) (fst ru x) ≡ fst S.q16-inclusion (Iso.fun (fst u-iso) x)
      rv-square : (x : fst V)
        → Iso.fun (fst t-iso) (fst rv x) ≡ fst S.dic3-inclusion (Iso.fun (fst v-iso) x)

  Lifting : (ℓC : Level)
    → Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV (ℓ-max ℓL (ℓ-max ℓT (ℓ-suc ℓC))))))
  Lifting ℓC = (A : AbGroup ℓC)
    (a : GroupHom U (AbGroup→Group A)) (b : GroupHom V (AbGroup→Group A))
    → ((x : fst J) → fst a (fst ju x) ≡ fst b (fst jv x))
    → PT.∥ (Σ[ p ∈ (GroupHom L (AbGroup→Group A) × GroupHom T (AbGroup→Group A)) ]
      (((x : fst U) → fst a x ≡ AbGroupStr._+_ (snd A)
        (fst (fst p) (fst lu x)) (fst (snd p) (fst ru x)))
      × ((x : fst V) → fst b x ≡ AbGroupStr._+_ (snd A)
        (fst (fst p) (fst lv x)) (fst (snd p) (fst rv x))))) ∥₁

  lifting : {ℓC : Level} → Coordinates → Lifting ℓC
  lifting {ℓC = ℓC} coordinates A a b compatible = PT.∣ (answer , alongU , alongV) ∣₁
    where
    open Coordinates coordinates
    open AbGroupStr (snd A)
    Ui = fst u-iso
    Vi = fst v-iso
    Ji = fst j-iso

    au : GroupHom S.Q16 (AbGroup→Group A)
    au = compGroupHom (GroupIso→GroupHom (invGroupIso u-iso)) a
    bv : GroupHom S.Dic3 (AbGroup→Group A)
    bv = compGroupHom (GroupIso→GroupHom (invGroupIso v-iso)) b

    converted-compatible : (x : fst S.Common)
      → fst au (fst S.common-q16 x) ≡ fst bv (fst S.common-dic3 x)
    converted-compatible x = sym (cong (fst a) left) ∙ compatible y ∙ cong (fst b) right
      where
      y = Iso.inv Ji x
      left : fst ju y ≡ Iso.inv Ui (fst S.common-q16 x)
      left = sym (Iso.ret Ui (fst ju y)) ∙ cong (Iso.inv Ui)
        (ju-square y ∙ cong (fst S.common-q16) (Iso.sec Ji x))
      right : fst jv y ≡ Iso.inv Vi (fst S.common-dic3 x)
      right = sym (Iso.ret Vi (fst jv y)) ∙ cong (Iso.inv Vi)
        (jv-square y ∙ cong (fst S.common-dic3) (Iso.sec Ji x))

    input : O.Span.Compatible A
    input = (au , bv) , converted-compatible
    chart = O.Span.orbit-character-restriction A
    chosen = invEq chart input
    restricts = secEq chart input

    answer : GroupHom L (AbGroup→Group A) × GroupHom T (AbGroup→Group A)
    answer = compGroupHom (GroupIso→GroupHom l-iso) (fst chosen)
      , compGroupHom (GroupIso→GroupHom t-iso) (snd chosen)

    alongU : (x : fst U) → fst a x ≡ fst (fst answer) (fst lu x) + fst (snd answer) (fst ru x)
    alongU x = sym (cong (fst a) (Iso.ret Ui x))
      ∙ sym (cong (λ t → fst (fst (fst t)) (Iso.fun Ui x)) restricts)
      ∙ cong₂ _+_ (cong (fst (fst chosen)) (sym (lu-square x)))
          (cong (fst (snd chosen)) (sym (ru-square x)))

    alongV : (x : fst V) → fst b x ≡ fst (fst answer) (fst lv x) + fst (snd answer) (fst rv x)
    alongV x = sym (cong (fst b) (Iso.ret Vi x))
      ∙ sym (cong (λ t → fst (snd (fst t)) (Iso.fun Vi x)) restricts)
      ∙ cong₂ _+_ (cong (fst (fst chosen)) (sym (lv-square x)))
          (cong (fst (snd chosen)) (sym (rv-square x)))
