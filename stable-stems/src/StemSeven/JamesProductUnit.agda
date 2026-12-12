{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesProductUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; _·_)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc; 0≡m·0)
import Cubical.Data.Nat as Nat
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)
import StemSeven.JamesCross as C
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; isHomogeneousKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.Groups.SphereProduct
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

cross : S₊ 4 × S₊ 8 → coHomK 12
cross (x , y) = _⌣ₖ_ {n = 4} {m = 8} Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ

private
  unit : S₊∙ 4 →∙ coHomK-ptd 4
  unit = Tr.∣_∣ₕ , refl
  leftmost = compGroupIso (Hⁿ-Sⁿ≅Hⁿ-S¹×Sⁿ 7)
    (compGroupIso (×leftSuspensionIso 0 7) (compGroupIso (×leftSuspensionIso 1 7) (×leftSuspensionIso 2 7)))
  desuspend-product = GroupIso→GroupHom (invGroupIso leftmost)

  hat : S₊ 8 → coHomK 8
  hat = Tr.∣_∣ₕ
  module Left (f : S₊ 8 → coHomK 8) where
    lift-path : fst (GroupIso→GroupHom leftmost) ST.∣ f ∣₂ ≡
      ST.∣ (λ p → fst unit (fst p) ⌣ₖ f (snd p)) ∣₂
    lift-path = cong ST.∣_∣₂ (funExt λ { (x , y) → four x y })
      where
      one : (a : S₊ 1) (y : S₊ 8) → Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 f a y
        ≡ _⌣ₖ_ {n = 1} {m = 8} Tr.∣ a ∣ₕ (f y)
      one base y = refl
      one (loop i) y = refl
  
      two : (a : S₊ 2) (y : S₊ 8) →
        ↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 f) a y
        ≡ _⌣ₖ_ {n = 2} {m = 8} Tr.∣ a ∣ₕ (f y)
      two north y = refl
      two south y = refl
      two (merid a i) y j = Kn→ΩKn+1 9 (one a y j) i
  
      three : (a : S₊ 3) (y : S₊ 8) →
        ↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 f)) a y
        ≡ _⌣ₖ_ {n = 3} {m = 8} Tr.∣ a ∣ₕ (f y)
      three north y = refl
      three south y = refl
      three (merid a i) y j = Kn→ΩKn+1 10 (two a y j) i
  
      four : (a : S₊ 4) (y : S₊ 8) →
        ↑Sⁿ×Sᵐ→Kₙ₊ₘ 2 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 f))) a y
        ≡ _⌣ₖ_ {n = 4} {m = 8} Tr.∣ a ∣ₕ (f y)
      four north y = refl
      four south y = refl
      four (merid a i) y j = Kn→ΩKn+1 11 (three a y j) i
  
  factor : (m n : ℕ) → m Nat.· n ≡ 1 → n ≡ 1
  factor zero _ p = Empty.rec (snotz (sym p))
  factor (suc m) zero p = Empty.rec (snotz (sym p ∙ sym (0≡m·0 (suc m))))
  factor (suc m) (suc zero) _ = refl
  factor (suc m) (suc (suc n)) p = Empty.rec (snotz (injSuc p))

  integral-unit : (h : GroupHom ℤGroup ℤGroup) (z : ℤ) →
    fst h z ≡ pos 1 → abs z ≡ 1
  integral-unit h z hit = factor (abs (fst h (pos 1))) (abs z) (Nat.·-comm _ _
    ∙ sym (abs· z (fst h (pos 1))) ∙ cong abs
      (ℤ·≡· z (fst h (pos 1)) ∙ sym (homPresℤ· h (pos 1) z) ∙ cong (fst h) (rUnitℤ·ℤ z) ∙ hit))


  binary : GroupHom (coHomGr 12 (S₊ 4 × S₊ 8)) ℤGroup
  binary = compGroupHom desuspend-product (GroupIso→GroupHom (C.sphereDegree 7))
  degree = Hⁿ-Sⁿ≅ℤ 11
  abstract
    binary-unit : fst binary ST.∣ cross ∣₂ ≡ pos 1
    binary-unit = cong (fst binary) (sym (Left.lift-path hat))
      ∙ cong (Iso.fun (fst (C.sphereDegree 7))) (Iso.ret (fst leftmost) ST.∣ hat ∣₂)
      ∙ C.sphereDegree-gen 7


module Along (coordinates : S₊ 4 × S₊ 8 → S₊ 12) where
  private
    pull = compGroupHom (coHomMorph 12 coordinates) binary
    test = compGroupHom (GroupIso→GroupHom (invGroupIso degree)) pull

  abstract
    cross-unit : (f : S₊ 12 → coHomK 12) →
      ST.∣ f ∘ coordinates ∣₂ ≡ ST.∣ cross ∣₂ → abs (fst (GroupIso→GroupHom degree) ST.∣ f ∣₂) ≡ 1
    cross-unit f p = integral-unit test (fst (GroupIso→GroupHom degree) ST.∣ f ∣₂)
      (cong (fst pull) (Iso.ret (fst degree) ST.∣ f ∣₂)
      ∙ cong (fst binary) p ∙ binary-unit)

-- The same functional detects the integral cross class modulo three.
read-cross : GroupHom (coHomGr 12 (S₊ 4 × S₊ 8)) ℤGroup
read-cross = binary

read-cross-unit : fst read-cross ST.∣ cross ∣₂ ≡ pos 1
read-cross-unit = binary-unit
