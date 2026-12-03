{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.AttachingConeBottomWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; <-irrefl)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import HopfInvariantOne.Geometry.SphereConeRestriction as Restrict
import HopfInvariantOne.Geometry.CofiberCounit as Cof

-- An operation detecting any class of the bottom degree detects every
-- extension of the fundamental class across the same attaching cone.
module At (k a d : ℕ) (above : 2 + k ≤ suc a) (f : S₊∙ (suc a) →∙ S₊∙ (2 + k))
  (θ : EM∙ ℤ/2 (2 + k) →∙ EM∙ ℤ/2 d) where
  private module C = Cof.PointedArrow f
  private module B = Bottom.Sphere k
  private module R = Restrict.At k a (λ p → <-irrefl (subst (2 + k ≤_) (sym p) above)) f

  act : coHomRed (2 + k) ℤ/2 C.Cofiber → coHomRed d ℤ/2 C.Cofiber
  act = ST.map (θ ∘∙_)

  private
    generate : (z : C.Cofiber →∙ EM∙ ℤ/2 (2 + k)) → ¬ (act ST.∣ z ∣₂ ≡ 0ₕ∙ d)
      → z ∘∙ C.quotient ≡ B.P.I.fundamental
    generate z nz = B.Cone.bottom-generator a above f z λ h →
      nz (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
        (funExt λ x → cong (θ .fst) (h x ∙ z .snd) ∙ θ .snd)))

    generator : (x : coHomRed (2 + k) ℤ/2 C.Cofiber) → ¬ (act x ≡ 0ₕ∙ d)
      → coHomFun∙ (2 + k) C.quotient x ≡ ST.∣ B.P.I.fundamental ∣₂
    generator = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit)
      λ z nz → cong ST.∣_∣₂ (generate z nz)

  detects-extension : (x y : coHomRed (2 + k) ℤ/2 C.Cofiber) → ¬ (act x ≡ 0ₕ∙ d)
    → coHomFun∙ (2 + k) C.quotient y ≡ ST.∣ B.P.I.fundamental ∣₂ → ¬ (act y ≡ 0ₕ∙ d)
  detects-extension x y detected agrees zero = detected
    (cong act (R.unique-extension (generator x detected ∙ sym agrees)) ∙ zero)
