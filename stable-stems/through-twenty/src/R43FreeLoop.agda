{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43FreeLoop where

-- To evaluate the last equation, one may replace the middle pair
-- by any representatives of their cohomology classes. The comparison
-- of representatives contributes a loop of R43, killed by the mark.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import TwentyRelativeDomain using (add)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import ProbeRotationColumns using (M; entry)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
open import SuspendedProjectiveClass using (K)
open import SqFreeLoops using (module L) renaming (module At to Sq)
import EMTrackTest
module F = EMTrackTest.F
module E = EMTrackTest.At 58

operation : M →∙ K 60
operation = add 60 (Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 54 2 ∘∙ (Sq⁺∙ 53 1 ∘∙ entry 3)))
  (add 60 (Sq⁺∙ 55 5 ∘∙ (Sq⁺∙ 54 1 ∘∙ entry 4)) (Sq⁺∙ 53 7 ∘∙ entry 3))

-- The loop formula is also used after a change of test space.
module Differential where
  R : typ (K 52) → typ (K 53) → typ (K 59)
  R x y = _+ₖ_ {G = ℤ/2} {n = 59} (Sq⁺ 55 4 (Sq⁺ 53 2 (Sq⁺ 52 1 x)))
    (_+ₖ_ {G = ℤ/2} {n = 59} (Sq⁺ 54 5 (Sq⁺ 53 1 y)) (Sq⁺ 52 7 x))
  a = fst (entry 3)
  b = fst (entry 4)
  f = fst operation

  abstract
    linear : {z : typ M} (p : z ≡ z) →
      L.val 59 (cong f p) ≡ R (L.val 52 (cong a p)) (L.val 53 (cong b p))
    linear p =
      let x = cong a p
          y = cong b p
          x₁ = cong (Sq⁺ 53 1) x
          y₁ = cong (Sq⁺ 54 1) y
          x₂ = cong (Sq⁺ 54 2) x₁
          u = cong (Sq⁺ 56 4) x₂
          v = cong (Sq⁺ 55 5) y₁
          w = cong (Sq⁺ 53 7) x
      in L.plus 59 u (cong₂ (_+ₖ_ {G = ℤ/2} {n = 60}) v w) ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 59})
        (Sq.loop 55 4 x₂ ∙ cong (Sq⁺ 55 4)
          (Sq.loop 53 2 x₁ ∙ cong (Sq⁺ 53 2) (Sq.loop 52 1 x)))
        (L.plus 59 v w ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 59})
          (Sq.loop 54 5 y₁ ∙ cong (Sq⁺ 54 5) (Sq.loop 53 1 y)) (Sq.loop 52 7 x))

open Differential

module On (W : Pointed₀) (character : AbGroupHom (H W 59) Scalars)
    (kills : (x : fst (H W 52)) (y : fst (H W 53)) →
      fst character (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
        (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)) ≡ false) where
  module S = E.On W character
  private
    abstract
      evaluated : (x : W →∙ K 52) (y : W →∙ K 53) →
        fst character (E.D.class W (λ w → R (fst x w) (fst y w))) ≡ false
      evaluated x y =
        let z = add 59
              (Sq⁺∙ 55 4 ∘∙ (Sq⁺∙ 53 2 ∘∙ (Sq⁺∙ 52 1 ∘∙ x)))
              (add 59 (Sq⁺∙ 54 5 ∘∙ (Sq⁺∙ 53 1 ∘∙ y)) (Sq⁺∙ 52 7 ∘∙ x))
        in cong (fst character) (E.D.pointed W z) ∙ kills ∣ x ∣₂ ∣ y ∣₂

      zero : (x : typ W → typ (K 52)) (y : typ W → typ (K 53)) →
        fst character (E.D.class W (λ w → R (x w) (y w))) ≡ false
      zero x y =
        let pr = F.is-set (fst character (E.D.class W (λ w → R (x w) (y w)))) false
        in T.rec pr (λ (s : x (pt W) ≡ pt (K 52)) →
          T.rec pr (λ (t : y (pt W) ≡ pt (K 53)) → evaluated (x , s) (y , t))
            (inhabited (isConnectedPath 1 (isConnectedSubtr 2 52 (isConnectedEM {G' = ℤ/2} 53))
              (y (pt W)) (pt (K 53)))))
          (inhabited (isConnectedPath 1 (isConnectedSubtr 2 51 (isConnectedEM {G' = ℤ/2} 52))
            (x (pt W)) (pt (K 52))))

  module Along {u v : typ W → typ M} where
    Link = (w : typ W) → u w ≡ v w

    abstract
      invariant : (p q : Link) →
        S.read (λ w → cong f (p w)) (λ w → cong f (q w)) ≡ false
      invariant p q = cong (fst character) (cong (E.D.class W) (funExt λ w →
        cong (L.val 59) (sym (cong-∙ f (sym (p w)) (q w))) ∙ linear (sym (p w) ∙ q w)))
        ∙ zero (λ w → L.val 52 (cong a (sym (p w) ∙ q w)))
            (λ w → L.val 53 (cong b (sym (p w) ∙ q w)))
