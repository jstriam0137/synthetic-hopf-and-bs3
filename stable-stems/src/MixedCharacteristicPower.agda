{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedCharacteristicPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (ΩKn+1→Kn-refl)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
import StemThree.MixedCoverSphereDegree as Sphere
import CofiberLoopPower
open import MixedSphereFour public using (bottom; bottom-unit; bottom-multiply)

-- First calculate inside H⁴(S⁴), then apply the sphere coordinate. Keep
-- the two factors variable while proving the law for concatenation.
private
  H = coHomGr 4 (S₊ 4)
  gen : coHom 4 (S₊ 4)
  gen = ST.∣ T.∣_∣ₕ ∣₂

  loops = S₊ 4 → typ (Ω (S₊∙ 5))
  measure : loops → coHom 4 (S₊ 4)
  measure f = ST.∣ (λ x → bottom (f x)) ∣₂

  abstract
    add : (f g : loops) → measure (λ x → f x ∙ g x) ≡ measure f +[ 4 ]ₕ measure g
    add f g i = ST.∣ (λ x → bottom-multiply (f x) (g x) i) ∣₂

    at-zero : measure (λ _ → refl) ≡ 0ₕ 4
    at-zero i = ST.∣ (λ _ → ΩKn+1→Kn-refl 4 i) ∣₂

sphere = Sphere.degree 3
sphere-read = GroupIso→GroupHom sphere

module On (h : S₊∙ 7 →∙ S₊∙ 4) where
  module Test = CofiberLoopPower.On 6 (S₊∙ 4) h

  power-class : ℕ → coHom 4 (S₊ 4)
  power-class k = measure (Test.power k .fst)

  private
    unit : measure (Test.σ .fst) ≡ gen
    unit i = ST.∣ (λ x → bottom-unit x i) ∣₂

  abstract
    power-multiple : (k : ℕ) → power-class k ≡ pos k ℤ[ H ]· gen
    power-multiple zero = at-zero
    power-multiple (suc k) = add (Test.σ .fst) (Test.power k .fst)
      ∙ cong₂ (_+ₕ_ {n = 4}) unit (power-multiple k)

    power-coordinate : (k : ℕ) → sphere-read .fst (power-class k) ≡ pos k
    power-coordinate k = cong (sphere-read .fst) (power-multiple k)
      ∙ homPresℤ· sphere-read gen (pos k)
      ∙ cong (pos k ℤ[ ℤGroup ]·_) (Sphere.generator-unit 3)
      ∙ rUnitℤ·ℤ (pos k)
