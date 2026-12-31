{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CompareTop where

-- Compare two attachments with the same attaching sphere. A class
-- detected by an operation on the spherical cone is still detected on
-- the larger complex if the latter has no classes in the degree of
-- the attaching sphere. The gap between the spheres can be arbitrary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (<→≢; <-suc; <-trans; _<_; suc-≤-suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open IsGroupHom

private
  H : ℕ → Pointed₀ → Type
  H d Y = coHomRed d ℤ/2 Y

module Attach (d m : ℕ) (sep : suc d < 2 + m) {C : Pointed₀} (c : S₊∙ (3 + m) →∙ C) where
  module A = PointedArrow c
  private module Lo = LES.Sequence c ℤ/2 (suc d)
  abstract
    unique : isInjective Lo.E⁺.quotient-pullback
    unique x k = PT.rec (ST.squash₂ _ _) (λ { (z , e) → sym e
      ∙ cong (fst Lo.connecting) (Sphere.Initial.other-degree (2 + m) d (<→≢ (<-trans sep <-suc)) z)
      ∙ pres1 (snd Lo.connecting) })
      (Lo.kernel-quotient-image-connecting x k)

  module Along (h : S₊∙ (3 + m) →∙ S₊∙ (2 + d)) (q : C →∙ S₊∙ (2 + d))
    (align : q ∘∙ c ≡ h) (gap : (x : H (3 + m) C) → x ≡ 0ₕ∙ _) where
    module B = PointedArrow h
    module F = Square.At c h (idfun∙ _) q (λ x → cong (λ z → fst z x) align)
    private
      module L = LES.Sequence c ℤ/2 (3 + m)
        using (module E; connecting; connecting-injective-if-restriction-zero)
      module R = LES.Sequence h ℤ/2 (3 + m) using (connecting; kernel-quotient-image-connecting)
      module D = Exact.Exact h ℤ/2 (2 + d) using (kernel-to-image)
      module U = Exact.Functor ℤ/2 (2 + d) using (compose; homotopy)

    abstract
      reflects : (x : H (4 + m) B.Cofiber) →
        coHomFun∙ (4 + m) F.map x ≡ 0ₕ∙ _ → x ≡ 0ₕ∙ _
      reflects x zero = PT.rec (ST.squash₂ _ _) finish
        (R.kernel-quotient-image-connecting x
          (Sphere.Initial.other-degree (suc d) (3 + m) (λ p → <→≢ (<-trans (suc-≤-suc sep) <-suc) (sym p)) _))
        where
        finish : (Σ[ y ∈ H (3 + m) (S₊∙ (3 + m)) ] fst R.connecting y ≡ x) → x ≡ 0ₕ∙ _
        finish (y , eq) = sym eq ∙ cong (fst R.connecting)
          (L.connecting-injective-if-restriction-zero
            (λ t → cong (fst L.E.restriction) (gap t) ∙ pres1 (snd L.E.restriction)) y
            (cong (fst L.connecting) (sym (Exact.Functor.identity ℤ/2 (3 + m) _ y))
              ∙ sym (F.In.connecting-square ℤ/2 (3 + m) y)
              ∙ cong (coHomFun∙ (4 + m) F.map) eq ∙ zero)) ∙ pres1 (snd R.connecting)

      extends : (z : H (2 + d) (S₊∙ (2 + d))) (x : H (2 + d) A.Cofiber) →
        coHomFun∙ (2 + d) A.quotient x ≡ coHomFun∙ (2 + d) q z →
        PT.∥ Σ[ y ∈ H (2 + d) B.Cofiber ]
          Σ[ p ∈ (coHomFun∙ (2 + d) B.quotient y ≡ z) ] coHomFun∙ (2 + d) F.map y ≡ x ∥₁
      extends z x e = PT.map (λ { (y , p) → y , p , isInjective→isMono Lo.E⁺.quotient-pullback unique
        (U.compose A.quotient F.map y
          ∙ U.homotopy (F.map ∘∙ A.quotient) (B.quotient ∘∙ q) (λ _ → refl) y
          ∙ sym (U.compose q B.quotient y) ∙ cong (coHomFun∙ (2 + d) q) p ∙ sym e) })
        (D.kernel-to-image z (Sphere.Initial.other-degree (2 + m) (suc d) (<→≢ (suc-≤-suc sep)) _))
