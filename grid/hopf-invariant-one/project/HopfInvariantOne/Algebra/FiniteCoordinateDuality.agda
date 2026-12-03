{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCoordinateDuality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; isoFunInjective)
open import Cubical.Data.Bool using (Bool; true; false; _and_; _⊕_; and-identityʳ)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; GroupHom≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Direct

module At (I : Type₀) (finite : isFinSet I) where
  module D = Direct.Canonical I (isFinSet→Discrete finite) Scalars
  private
    scale : Bool → AbGroupHom Scalars Scalars
    scale false = (λ _ → false) , makeIsGroupHom λ _ _ → refl
    scale true = (λ x → x) , makeIsGroupHom λ _ _ → refl
    unit : ∀ c → scale c .fst true ≡ c
    unit false = refl
    unit true = refl
  module From (H : AbGroup ℓ-zero) (chart : AbGroupEquiv H D.Coordinates) where
    Dual = HomAbGroup H Scalars
    coord : I → Dual .fst
    coord i = (λ x → chart .fst .fst x i) , makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (chart .snd) x y) i
    private
      chosen = compGroupEquiv (D.equivalence finite) (invGroupEquiv chart)
      c = GroupEquiv→GroupHom chosen
      axis : I → H .fst
      axis = λ i → c .fst (D.S.basis i .fst true)
      values : AbGroupHom Dual D.Coordinates
      values .fst h i = h .fst (axis i)
      values .snd = makeIsGroupHom {f = λ (h : Dual .fst) (i : I) → h .fst (axis i)} λ _ _ → refl
      linear : D.Coordinates .fst → AbGroupHom D.S.Total Scalars
      linear v = UP.⊕HIT→H-hom I D.S.Carrier D.S.structure Scalars (λ i → scale (v i))
      interpolate : D.Coordinates .fst → Dual .fst
      interpolate v = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv chosen)) (linear v)
      section : ∀ v → values .fst (interpolate v) ≡ v
      section v = funExt λ i → cong (linear v .fst) (retEq (chosen .fst) (D.S.basis i .fst true)) ∙ unit (v i)
      inverse : ∀ h → interpolate (values .fst h) ≡ h
      inverse h = GroupHom≡ (funExt λ x → agrees (invEq (chosen .fst) x) ∙ cong (h .fst) (secEq (chosen .fst) x))
        where
        input = linear (values .fst h)
        output = compGroupHom c h
        at : ∀ i b → input .fst (D.S.basis i .fst b) ≡ output .fst (D.S.basis i .fst b)
        at i true = unit (values .fst h i)
        at i false = IsGroupHom.pres1 (compGroupHom (D.S.basis i) input .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (D.S.basis i) output .snd))
        agrees = D.S.hom-agreement Scalars input output at
      eval-equiv : AbGroupEquiv Dual D.Coordinates
      eval-equiv .fst = isoToEquiv (iso (values .fst) interpolate section inverse)
      eval-equiv .snd = values .snd
      encode = compGroupEquiv (D.equivalence finite) (invGroupEquiv eval-equiv)
      symmetric : ∀ i j → D.forward .fst (D.S.basis i .fst true) j ≡ D.forward .fst (D.S.basis j .fst true) i
      symmetric i j = decide (isFinSet→Discrete finite i j)
        where
        decide : Dec (i ≡ j) → D.forward .fst (D.S.basis i .fst true) j ≡ D.forward .fst (D.S.basis j .fst true) i
        decide (yes e) = D.coordinate-same i j e true ∙ sym (D.coordinate-same j i (sym e) true)
        decide (no ne) = D.basis-off-diagonal i j ne true ∙ sym (D.basis-off-diagonal j i (λ p → ne (sym p)) true)
    abstract
      equivalence : AbGroupEquiv D.S.Total Dual
      equivalence = encode
      on-generator : ∀ i → equivalence .fst .fst (D.S.basis i .fst true) ≡ coord i
      on-generator i = isoFunInjective (equivToIso (eval-equiv .fst)) _ _
        (secEq (eval-equiv .fst) (D.forward .fst (D.S.basis i .fst true)) ∙ funExt λ j → symmetric i j
          ∙ sym (funExt⁻ (secEq (chart .fst) (D.forward .fst (D.S.basis j .fst true))) i))
