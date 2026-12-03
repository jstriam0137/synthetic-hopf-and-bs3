{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedExternalCupLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; _+ₕ∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul-distrib-left; mul-distrib-right)
import HopfInvariantOne.Geometry.SmashCupCartan as Cup
import HopfInvariantOne.Geometry.ExternalSquareProduct as E

private
  add : {A : Pointed₀} (n : ℕ) → (A →∙ EM∙ ℤ/2 n) → (A →∙ EM∙ ℤ/2 n) → A →∙ EM∙ ℤ/2 n
  add n f g .fst x = f .fst x +ₖ g .fst x
  add n f g .snd = cong₂ (_+ₖ_ {G = ℤ/2} {n = n}) (f .snd) (g .snd) ∙ rUnitₖ n (0ₖ n)
module At (X Y : Pointed₀) (p q : ℕ) where
  Z = X ⋀∙ Y
  k = p + q
  cross = E.At.cross X Y p q
  private
    raw : (X →∙ EM∙ ℤ/2 p) → (Y →∙ EM∙ ℤ/2 q) → Z →∙ EM∙ ℤ/2 k
    raw f b = Cup.cup p q ∘∙ (f ⋀→∙ b)
    left-law : (f g : X →∙ EM∙ ℤ/2 p) (b : Y →∙ EM∙ ℤ/2 q) → raw (add p f g) b ≡ add k (raw f b) (raw g b)
    left-law f g b = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) {f = raw (add p f g) b} {g = add k (raw f b) (raw g b)}
      (λ x y → mul-distrib-right p q (f .fst x) (g .fst x) (b .fst y))
    right-law : (f : X →∙ EM∙ ℤ/2 p) (a b : Y →∙ EM∙ ℤ/2 q) → raw f (add q a b) ≡ add k (raw f a) (raw f b)
    right-law f a b = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) {f = raw f (add q a b)} {g = add k (raw f a) (raw f b)}
      (λ x y → mul-distrib-left p q (f .fst x) (a .fst y) (b .fst y))
  abstract
    left : (b : coHomRed q ℤ/2 Y) (x y : coHomRed p ℤ/2 X) → cross (x +ₕ∙ y) b ≡ cross x b +ₕ∙ cross y b
    left = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ b x y → cong ST.∣_∣₂ (left-law x y b)
    right : (a : coHomRed p ℤ/2 X) (x y : coHomRed q ℤ/2 Y) → cross a (x +ₕ∙ y) ≡ cross a x +ₕ∙ cross a y
    right = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ a x y → cong ST.∣_∣₂ (right-law a x y)
  left-hom : (b : coHomRed q ℤ/2 Y) → AbGroupHom (coHomRedGr p ℤ/2 X) (coHomRedGr k ℤ/2 Z)
  left-hom b = (λ x → cross x b) , makeIsGroupHom (left b)
  right-hom : (a : coHomRed p ℤ/2 X) → AbGroupHom (coHomRedGr q ℤ/2 Y) (coHomRedGr k ℤ/2 Z)
  right-hom a = cross a , makeIsGroupHom (right a)

module Transport (X : Pointed₀) where
  V : ℕ → Type₀
  V n = coHomRed n ℤ/2 X
  hom : (p q : ℕ) (e : p ≡ q) → AbGroupHom (coHomRedGr p ℤ/2 X) (coHomRedGr q ℤ/2 X)
  hom p q e .fst = subst V e
  hom p q e .snd = makeIsGroupHom (J (λ q e → (x y : V p) → subst V e (x +ₕ∙ y) ≡ subst V e x +ₕ∙ subst V e y)
    (λ x y → transportRefl (x +ₕ∙ y) ∙ sym (cong₂ _+ₕ∙_ (transportRefl x) (transportRefl y))) e)
