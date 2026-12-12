{-# OPTIONS --safe --cubical --guardedness #-}
module MixedSphereFour where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Int.Base as Int
open import Cubical.Data.Int.Properties using (+Comm)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

bottom : typ (Ω (S₊∙ 5)) → coHomK 4
bottom l = ΩKn+1→Kn 4 (cong T.∣_∣ₕ l)

bottom-unit : (b : S₊ 4) → bottom (toSuspPointed (S₊∙ 4) .fst b) ≡ T.∣ b ∣ₕ
bottom-unit b = Iso.ret (Iso-Kn-ΩKn+1 4) T.∣ b ∣ₕ

bottom-multiply : (p q : typ (Ω (S₊∙ 5))) → bottom (p ∙ q) ≡ bottom p +[ 4 ]ₖ bottom q
bottom-multiply p q = cong (ΩKn+1→Kn 4) (congFunct T.∣_∣ₕ p q)
  ∙ ΩKn+1→Kn-hom 4 (cong T.∣_∣ₕ p) (cong T.∣_∣ₕ q)

