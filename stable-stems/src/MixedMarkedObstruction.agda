{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedMarkedObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (preCompEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import MixedSignedDegree as Sign
import MixedSlant as S
import SmallProjectiveDesuspension as Stage
import SignedProjectiveCube as O

H = coHomGr 2 (S₊ 2)
module SG = Sign.At H
chart : S₊ 2 → O.CP.HP 1
chart = invEq Stage.line
mark : S₊ 2 → O.X
mark = λ z → O.line (chart z)
gen : fst H
gen = ST.∣ T.∣_∣ₕ ∣₂

private
  κ : GroupHom (coHomGr 2 O.X) H
  κ = coHomMorph 2 mark
  mark-doubles : (k : ℕ) → fst κ (O.power-of-two k) ≡ SG.doubles k (fst κ O.c)
  mark-doubles zero = refl
  mark-doubles (suc k) = IsGroupHom.pres· (snd κ) _ _
    ∙ cong₂ (λ x y → x +[ 2 ]ₕ y) (mark-doubles k) (mark-doubles k)

  pull : coHom 2 (O.CP.HP 1) → fst H
  pull = coHomFun 2 chart
  mark-injective : (a b : coHom 2 (O.CP.HP 1)) → pull a ≡ pull b → a ≡ b
  mark-injective = isoFunInjective (ST.setTruncIso (equivToIso (preCompEquiv (invEquiv Stage.line))))

  composite : (u : coHom 2 O.X) → pull (coHomFun 2 O.line u) ≡ fst κ u
  composite = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

module Test (g : O.X → typ S.W) where
  top : coHom 2 (S₊ 2)
  top = ST.∣ (λ z → O.stable-class (g (mark z))) ∣₂
  private
    l : coHom 2 (O.CP.HP 1)
    l = ST.∣ (λ z → O.stable-class (g (O.line z))) ∣₂
    v = coHomFun 2 O.line (O.power-of-two 4)
    bottom = fst κ (O.power-of-two 4)
    reflect-sign : SG.Signed top bottom → (l ≡ v) ⊎ (l ≡ coHomFun 2 O.line (-ₕ O.power-of-two 4))
    reflect-sign (inl p) = inl (mark-injective l v (p ∙ sym (composite (O.power-of-two 4))))
    reflect-sign (inr p) = inr (mark-injective l (-ₕ v) (p
      ∙ cong (-ₕ_) (sym (composite (O.power-of-two 4)))
      ∙ sym (IsGroupHom.presinv (coHomMorph 2 chart .snd) v)) ∙ sym (IsGroupHom.presinv (coHomMorph 2 O.line .snd) (O.power-of-two 4)))

  obstruct : SG.Signed (fst κ O.c) gen → SG.Signed top (pos 16 ℤ[ H ]· gen) → ⊥
  obstruct axis degree = O.no-stable-map 4 g (reflect-sign (SG.chain degree
    (SG.reverse (SG.chain (inl (mark-doubles 4)) (SG.compare 4 axis)))))
