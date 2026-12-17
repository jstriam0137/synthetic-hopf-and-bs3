{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdAddition where

-- Specialize the pinch law to the three companion brackets in π₁₆(S⁹).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; ∙Π; ∙Π-rUnit)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import HigherStems.ScalarComposition using (degree)
open import SuspendedClasses using (normalize)
import HigherStems.Toda as Toda
open import TodaThreeWord using (triple; pinch)
import TodaThreeWord

open import TodaDegreeSum using (module Data; module At; F; G)
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import BetaOne as B using (α₁)

Law : F → G → Type₀
Law a b = At.L.Candidate a b → At.R.Candidate a b → T.∥ At.Sum a b ∥₁

private
  abstract
    standard : (n : ℕ) → triple (S₊∙ (suc n)) ≡ degree (suc n) 3
    standard n = pinch (S₊∙ (suc n)) ∙ cong (∙Π u) (cong (∙Π u) (sym (∙Π-rUnit u)))
      where
      u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))
      u = idfun∙ _

Spec : (f : F) (g : G) → (a : S₊∙ 9 →∙ S₊∙ 9) →
  (b : S₊∙ 12 →∙ S₊∙ 12) → (c : S₊∙ 15 →∙ S₊∙ 15) → Type₀
Spec f g a b c = Data.L.Candidate f g a b c → Data.R.Candidate f g a b c → T.∥ Data.Sum f g a b c ∥₁

module From (a : S₊∙ 10 →∙ S₊∙ 7) (b : S₊∙ 13 →∙ S₊∙ 10) where
  f = suspMap 9 a
  g = suspMap 12 b
  left = suspMap 10 f
  right = suspMap 13 g

  private
    u = suspFun∙ (fst f)
    v = suspFun∙ (fst g)
    module V = Data u v (triple (S₊∙ 8)) (triple (S₊∙ 11)) (triple (S₊∙ 14))

    module Witness (p : f ∘∙ g ≡ const∙ _ _) where
      t : (fst f ∘ fst g , refl) ≡ const∙ (S₊∙ 14) (S₊∙ 8)
      t = ΣPathP (refl , rUnit refl) ∙ p
      module P = TodaThreeWord.At (pt (S₊∙ 14)) (fst f) (fst g) t
      abstract
        choice : V.L.LeftNull → V.R.RightNull → V.Sum
        choice x y = V.L.from-choices C.left , V.R.from-choices C.right ,
          V.M.from-choices C.middle , cong ST.∣_∣₂ C.formula
          where
          module C = P.Choices x y

        law : V.L.Candidate → V.R.Candidate → T.∥ V.Sum ∥₁
        law (_ , l) (_ , r) = T.map2 (λ x y → choice (fst (fst x)) (snd (fst y))) l r

  abstract
    addition : ST.∣ f ∘∙ g ∣₂ ≡ 1π' 14 → Law left right
    addition q = transport (λ i → Spec (normalize 10 f i) (normalize 13 g i)
      (standard 7 i) (standard 10 i) (standard 13 i))
      (λ l r → T.rec T.squash₁ (λ p → Witness.law p l r) (Iso.fun ST.PathIdTrunc₀Iso q))

private
  module P = From (α₁ 2) (α₁ 5)
  H = π'Gr 13 (S₊∙ 8)
  module X = GroupStr (snd H)
  abstract
    zero : ST.∣ P.f ∘∙ P.g ∣₂ ≡ 1π' 14
    zero = sym (X.·IdR _) ∙ cong (X._·_ ST.∣ P.f ∘∙ P.g ∣₂)
      (sym (Chart.period 1 H (sixth-stem 0) ST.∣ P.f ∘∙ P.g ∣₂))
      ∙ sym (homPresℤ· (π'∘∙Hom 13 P.f) ST.∣ P.g ∣₂ (pos 3))
      ∙ cong (fst (π'∘∙Hom 13 P.f))
          (cong (pos 3 ℤ[ π'Gr 13 (S₊∙ 11) ]·_) (B.step 5) ∙ B.three 6)
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 13 P.f))

    first : ST.∣ P.left ∣₂ ≡ ST.∣ α₁ 4 ∣₂
    first = cong (ST.map (suspMap 10)) (B.step 2) ∙ B.step 3
    last : ST.∣ P.right ∣₂ ≡ ST.∣ α₁ 7 ∣₂
    last = cong (ST.map (suspMap 13)) (B.step 5) ∙ B.step 6

abstract
  addition : Law (α₁ 4) (α₁ 7)
  addition = T.rec2 (isPropΠ2 λ _ _ → T.squash₁)
    (λ p q → subst2 Law p q (P.addition zero))
    (Iso.fun ST.PathIdTrunc₀Iso first) (Iso.fun ST.PathIdTrunc₀Iso last)
