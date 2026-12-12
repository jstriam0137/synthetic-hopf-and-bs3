{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DoubleSeven where

-- Postcomposition with degree two kills both π₈ and π₉ of S⁷
-- because these two groups are suspended and killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EtaPre using (module With)
open import StemSeven.MooreLow using (eight-seven; nine-seven)

A = S₊∙ 7
D = π'Gr 6 A
unit : fst D
unit = ST.∣ idfun∙ A ∣₂
d : A →∙ A
d = ∙Π (idfun∙ A) (idfun∙ A)
Degree : (A →∙ A) → Type₀
Degree f = Σ[ k ∈ ℤ ] Σ[ a ∈ abs k ≡ 4 ] ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit

private
  module H = GroupStr (snd D)
  flip : A →∙ A
  flip = -Π (idfun∙ A)
  scale : GroupHom D D
  scale = (pos 4 ℤ[ D ]·_) , makeIsGroupHom (ℤ·isHom (pos 4) (Group→AbGroup D (π'-comm 5)))

  abstract
    two : ST.∣ d ∣₂ ≡ pos 2 ℤ[ D ]· unit
    two = cong (unit H.·_) (sym (H.·IdR unit))

    four : ST.∣ d ∘∙ d ∣₂ ≡ pos 4 ℤ[ D ]· unit
    four = let t = π'∘∙Hom 6 d in
      cong (fst t) two ∙ homPresℤ· t unit (pos 2)
        ∙ cong (pos 2 ℤ[ D ]·_) (cong ST.∣_∣₂ (∘∙-idˡ d) ∙ two)
        ∙ sym (multiply D unit 2 2)

    annihilate : (n : ℕ) → 1 ≤ (11 ∸ n) → Exponent 2 (π'Gr (suc n) A) →
      (x : π' (suc (suc n)) A) → fst (π'∘∙Hom (suc n) d) x ≡ 1π' (suc (suc n))
    annihilate n c e = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      T.rec (ST.squash₂ _ _) (λ { (β , q) →
        let by = With.At.by β A in
        cong (fst (π'∘∙Hom (suc n) d)) (sym (cong ST.∣_∣₂ q))
          ∙ cong (fst by) two ∙ homPresℤ· by unit (pos 2) ∙ e _ })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap n 5)) f)

abstract
  eight : (x : π' 8 A) → fst (π'∘∙Hom 7 d) x ≡ 1π' 8
  eight = annihilate 6 (4 , refl) eight-seven

  nine : (x : π' 9 A) → fst (π'∘∙Hom 8 d) x ≡ 1π' 9
  nine = annihilate 7 (3 , refl) nine-seven

  split : (v : A →∙ A) → Degree v →
    Σ[ g ∈ (A →∙ A) ] ST.∣ g ∘∙ (d ∘∙ d) ∣₂ ≡ ST.∣ v ∣₂
  split v (k , a , p) with abs→⊎ k 4 a
  ... | inl q = idfun∙ A , cong ST.∣_∣₂ (∘∙-idʳ (d ∘∙ d)) ∙ four
    ∙ sym (p ∙ cong (_ℤ[ D ]· unit) q)
  ... | inr q = let t = π'∘∙Hom 6 flip in flip ,
    cong (fst t) four ∙ homPresℤ· t unit (pos 4)
      ∙ cong (fst scale) (cong ST.∣_∣₂ (∘∙-idˡ flip))
      ∙ IsGroupHom.presinv (snd scale) unit ∙ sym (ℤ·-negsuc D 3 unit)
      ∙ sym (p ∙ cong (_ℤ[ D ]· unit) q)
