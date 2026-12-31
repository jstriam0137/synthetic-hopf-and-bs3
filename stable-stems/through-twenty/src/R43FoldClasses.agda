{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43FoldClasses where

-- Match the pointwise normal form with the two cohomology classes.
-- Positive-degree representatives need no extra pointing data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂; PathIdTrunc₀Iso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed; coHomFun∙; _+ₕ∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdem using (E; add)
open import FibreBinaryBoundary using (scale)
open import SuspendedProjectiveClass using (K)
import R43Fold as F
import EMTrackClass
open IsGroupHom
module D (k : ℕ) = EMTrackClass.At ℤ/2 k

module On (W : Pointed₀) where
  module In (k : ℕ) where
    n = suc k
    iso = fst (coHom≅coHomRed k ℤ/2 W)
    class = D.class k W
    abstract
      plus : (f g : typ W → E n) → class (λ w → add n (f w) (g w)) ≡ class f +ₕ∙ class g
      plus f g = pres· (snd (coHom≅coHomRed k ℤ/2 W)) ∣ f ∣₂ ∣ g ∣₂
      scaled : (f : typ W → E n) (i : Bool) →
        class (λ w → F.scale n (f w) i) ≡ scale W n (class f) i
      scaled f false = D.pointed k W (const∙ _ _)
      scaled f true = refl
      compare : (f g : typ W → E n) → class f ≡ class g → T.∥ f ≡ g ∥₁
      compare f g e = Iso.fun PathIdTrunc₀Iso
        (sym (retEq iso ∣ f ∣₂) ∙ cong (invEq iso) e ∙ retEq iso ∣ g ∣₂)

  abstract
    first : (t : typ W → E 53) →
      In.class 53 (λ w → Sq⁺ 53 1 (t w)) ≡ SqRed⁺ 53 1 (In.class 52 t)
    first t = T.rec (squash₂ (In.class 53 (λ w → Sq⁺ 53 1 (t w))) (SqRed⁺ 53 1 (In.class 52 t))) go
      (inhabited (isConnectedPath 1 (isConnectedSubtr 2 52 (isConnectedEM {G' = ℤ/2} 53))
        (t (pt W)) (pt (K 53))))
      where
      go : (a : t (pt W) ≡ pt (K 53)) →
        In.class 53 (λ w → Sq⁺ 53 1 (t w)) ≡ SqRed⁺ 53 1 (In.class 52 t)
      go a = D.pointed 53 W (Sq⁺∙ 53 1 ∘∙ (t , a))
        ∙ cong (SqRed⁺ 53 1) (sym (D.pointed 52 W (t , a)))

  module Along {X : Pointed₀} (π : W →∙ X) (t : typ W → E 53) (s : typ W → E 54) where
    abstract
      left : (x : typ X → E 53) (i : Bool) →
        In.class 52 (λ w → F.left (x (fst π w)) (t w) i) ≡
          coHomFun∙ 53 π (D.class 52 X x) +ₕ∙ scale W 53 (In.class 52 t) i
      left x i = In.plus 52 (λ w → x (fst π w)) (λ w → F.scale 53 (t w) i)
        ∙ cong₂ _+ₕ∙_ (D.natural 52 π x) (In.scaled 52 t i)

      right : (y : typ X → E 54) (i j : Bool) →
        In.class 53 (λ w → F.right (y (fst π w)) (t w) (s w) i j) ≡
          coHomFun∙ 54 π (D.class 53 X y) +ₕ∙
            (scale W 54 (SqRed⁺ 53 1 (In.class 52 t)) j +ₕ∙ scale W 54 (In.class 53 s) i)
      right y i j = In.plus 53 (λ w → y (fst π w))
        (λ w → add 54 (F.scale 54 (Sq⁺ 53 1 (t w)) j) (F.scale 54 (s w) i))
        ∙ cong₂ _+ₕ∙_ (D.natural 53 π y)
          (In.plus 53 (λ w → F.scale 54 (Sq⁺ 53 1 (t w)) j) (λ w → F.scale 54 (s w) i)
            ∙ cong₂ _+ₕ∙_ (In.scaled 53 (λ w → Sq⁺ 53 1 (t w)) j
              ∙ cong (λ z → scale W 54 z j) (first t)) (In.scaled 53 s i))
