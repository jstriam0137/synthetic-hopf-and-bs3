{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalSlant where

-- Restrict a reduced product along S⁶, retaining the second factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; Square→compPath)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.HITs.S1 using (loop; base)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.LoopCoefficient using (null-loop)
open import TernaryCoefficientTower using (Coeff; module Coeff; module Lower; iterate)
import StemSeven.SphericalCartan as S
import RaiseFirstPower

private
  abstract
    common : (n : ℕ) (Y : Type₀) (f : S₊ (suc (suc n)) → Y) (b : Y) →
      ((x : S₊ (suc (suc n))) → f x ≡ b) →
      (x : S₊ (suc n)) → cong f (merid x) ≡ cong f (merid (ptSn (suc n)))
    common n Y f b h x = sym (compPathr-cancel (sym (h south)) _)
      ∙ cong (_∙ sym (h south)) (p x ∙ sym (p (ptSn (suc n)))) ∙ compPathr-cancel (sym (h south)) _
      where
      p : (z : S₊ (suc n)) → cong f (merid z) ∙ h south ≡ h north ∙ refl
      p z = Square→compPath {p = cong f (merid z)} {q = refl} {r = h north} {s = h south}
        (λ i → h (merid z i))

module On (n : ℕ) where
  d = suc n

  private
    at-point : (k : ℕ) (v : coHomK d) → S.cup k n (ptSn (suc k)) v ≡ 0ₖ (suc (suc (k + n)))
    at-point zero v = refl
    at-point (suc k) v = refl

  opaque
    unfolding iterate
    slant : (k : ℕ) {Y : Pointed₀} (a : Coeff (suc k + n) Y) (v : coHomK d) →
      ((x : S₊ (suc k)) → fst (Coeff.op a) (S.cup k n x v) ≡ pt Y) →
      fst (Coeff.op (iterate n (suc k) a)) v ≡ pt (RaiseFirstPower.Loops (suc k) Y)
    slant zero {Y} a v h = Lower.D.loop a v ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f)
      (null-loop (λ x → fst f (S.cup 0 n x v)) (pt Y) h base loop) ∙ ∙∙lCancel (snd f)
      where
      f : coHomK-ptd (2 + n) →∙ Y
      f = Coeff.op a
    slant (suc k) {Y} a v h = slant k (Lower.next a) v step
      where
      f : coHomK-ptd (3 + (k + n)) →∙ Y
      f = Coeff.op a
      g : coHomK-ptd (2 + (k + n)) →∙ Ω Y
      g = Coeff.op (Lower.next a)
      F : S₊ (suc (suc k)) → typ Y
      F x = fst f (S.cup (suc k) n x v)
      step : (x : S₊ (suc k)) → fst g (S.cup k n x v) ≡ refl
      step x = Lower.D.loop a (S.cup k n x v) ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f)
        (common k _ F (pt Y) h x)
        ∙ sym (Lower.D.loop a (S.cup k n (ptSn (suc k)) v)) ∙ cong (fst g) (at-point k v) ∙ snd g
