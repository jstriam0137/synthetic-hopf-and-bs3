{-# OPTIONS --safe --cubical --guardedness #-}
module RankOne.Generator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as St
open import Cubical.ZCohomology.Base using (coHom)
import Cubical.ZCohomology.Groups.Sn as Sn
open import Cubical.ZCohomology.GroupStructure using (coHomFun)
open import RankOne.CircleDelooping using (BU₁; first-Chern)

sphere-classifier : S₊ 2 → BU₁
sphere-classifier = Tr.∣_∣ₕ

number : coHom 2 (S₊ 2) → ℤ
number = Iso.fun (fst (Sn.Hⁿ-Sⁿ≅ℤ 1))

chern-number : number St.∣ sphere-classifier ∣₂ ≡ pos 1
chern-number = Sn.HⁿSⁿ-gen 1

pullback-first-Chern : coHomFun 2 sphere-classifier first-Chern ≡ St.∣ sphere-classifier ∣₂
pullback-first-Chern = refl

universal-class-on-sphere : number (coHomFun 2 sphere-classifier first-Chern) ≡ pos 1
universal-class-on-sphere = cong number pullback-first-Chern ∙ chern-number
