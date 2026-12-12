{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesCross where

open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.GroupStructure

open import Cubical.ZCohomology.Groups.Sn

open import Cubical.ZCohomology.Groups.SphereProduct
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv

open import Cubical.Data.Sigma
open import Cubical.Data.Int hiding (_+'_)
open import Cubical.Data.Nat hiding (_+_)
open import Cubical.Data.Unit
open import Cubical.Data.Sum renaming (rec to ⊎rec)

open import Cubical.HITs.Pushout
open import Cubical.HITs.S1
open import Cubical.HITs.Sn
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.HITs.Wedge
open import Cubical.HITs.Truncation
open import Cubical.HITs.SetTruncation
  renaming (elim to sElim ; elim2 to sElim2 ; map to sMap)
open import Cubical.HITs.PropositionalTruncation
  renaming (map to pMap ; rec to pRec)

open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.ZAction
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.Unit

open Iso
open IsGroupHom
open PlusBis

gx gy : coHom 4 (S₊ 4 × S₊ 4)
gx = ∣ (λ x → ∣ fst x ∣) ∣₂
gy = ∣ (λ x → ∣ snd x ∣) ∣₂

opaque
  fourthCrossIso : GroupIso (coHomGr 4 (S₊ 4)) (coHomGr 8 (S₊ 4 × S₊ 4))
  fourthCrossIso = compGroupIso (Hⁿ-Sⁿ≅Hⁿ-S¹×Sⁿ 3) (compGroupIso
    (×leftSuspensionIso 0 3) (compGroupIso (×leftSuspensionIso 1 3) (×leftSuspensionIso 2 3)))

  cross : fun (fst fourthCrossIso) ∣ ∣_∣ₕ ∣₂ ≡ gx ⌣ gy
  cross = cong ∣_∣₂ (funExt (uncurry four))
    where
    one : (a : S₊ 1) (y : S₊ 4) → Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 3 ∣_∣ₕ a y
      ≡ _⌣ₖ_ {n = 1} {m = 4} ∣ a ∣ₕ ∣ y ∣ₕ
    one base y = refl
    one (loop i) y = refl

    two : (a : S₊ 2) (y : S₊ 4) →
      ↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 3 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 3 ∣_∣ₕ) a y
      ≡ _⌣ₖ_ {n = 2} {m = 4} ∣ a ∣ₕ ∣ y ∣ₕ
    two north y = refl
    two south y = refl
    two (merid a i) y j = Kn→ΩKn+1 5 (one a y j) i

    three : (a : S₊ 3) (y : S₊ 4) →
      ↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 3 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 3 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 3 ∣_∣ₕ)) a y
      ≡ _⌣ₖ_ {n = 3} {m = 4} ∣ a ∣ₕ ∣ y ∣ₕ
    three north y = refl
    three south y = refl
    three (merid a i) y j = Kn→ΩKn+1 6 (two a y j) i

    four : (a y : S₊ 4) →
      ↑Sⁿ×Sᵐ→Kₙ₊ₘ 2 3 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 3 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 3 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 3 ∣_∣ₕ))) a y
      ≡ _⌣ₖ_ {n = 4} {m = 4} ∣ a ∣ₕ ∣ y ∣ₕ
    four north y = refl
    four south y = refl
    four (merid a i) y j = Kn→ΩKn+1 7 (three a y j) i

opaque
  sphereDegree : (n : ℕ) → GroupIso (coHomGr (suc n) (S₊ (suc n))) ℤGroup
  sphereDegree = Hⁿ-Sⁿ≅ℤ
  sphereDegree-gen : (n : ℕ) → fun (fst (sphereDegree n)) ∣ ∣_∣ₕ ∣₂ ≡ 1
  sphereDegree-gen = HⁿSⁿ-gen

productIso : GroupIso (coHomGr 8 (S₊ 4 × S₊ 4)) ℤGroup
productIso = compGroupIso (invGroupIso fourthCrossIso) (sphereDegree 3)

coordinates : {A B : Group₀} (i : GroupIso A B) (d : GroupIso A ℤGroup)
  (g : fst A) (v : fst B) → fun (fst i) g ≡ v → fun (fst d) g ≡ 1
  → fun (fst (compGroupIso (invGroupIso i) d)) v ≡ 1
coordinates i d g _ reflp unit =
  cong (fun (fst (compGroupIso (invGroupIso i) d))) (sym reflp)
  ∙ cong (fun (fst d)) (ret (fst i) g) ∙ unit

cross-unit : fun (fst productIso) (gx ⌣ gy) ≡ 1
cross-unit = coordinates {A = coHomGr 4 (S₊ 4)} {B = coHomGr 8 (S₊ 4 × S₊ 4)} fourthCrossIso (sphereDegree 3) ∣ ∣_∣ₕ ∣₂ (gx ⌣ gy) cross (sphereDegree-gen 3)

