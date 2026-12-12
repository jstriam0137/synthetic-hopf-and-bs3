{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HopfLoopPower where

-- For a map of Hopf dimensions, a null multiple of the suspension
-- kills the same multiple of every stable operation on the bottom
-- class of its original, unsuspended cone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Susp
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.HopfInvariant.Base using (Hopfα; HIPSphereCohomIso)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Projection using (Projection)
import CofiberLoopPower as L

Coefficients : (T : Pointed₀) (A : Type₀) → Group₀
Coefficients T A = πGr 0 ((A → typ T) , λ _ → pt T)

class : {T : Pointed₀} {A : Type₀} → (A → typ (Ω T)) → fst (Coefficients T A)
class p = ST.∣ funExt p ∣₂

module Action (n : ℕ) (T : Pointed₀) (f : coHomK n → typ (Ω T))
  (add : (x y : coHomK n) → f (x +ₖ y) ≡ f x ∙ f y) where
  operation : (A : Type₀) → GroupHom (coHomGr n A) (Coefficients T A)
  fst (operation A) = ST.map (λ g → funExt (λ a → f (g a)))
  snd (operation A) = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ g h → cong ST.∣_∣₂ (λ j i a → (add (g a) (h a)
      ∙ sym (congFunct (λ k → k a) (funExt λ x → f (g x)) (funExt λ x → f (h x)))) j i))

Y = typ (Ω (S₊∙ 9))
u : Y → coHomK 8
u p = ΩKn+1→Kn 8 (cong Tr.∣_∣ₕ p)

private
  abstract
    unit : (x : S₊ 8) → u (fst (Cubical.HITs.Susp.toSuspPointed (S₊∙ 8)) x) ≡ Tr.∣ x ∣ₕ
    unit x = Iso.ret (Iso-Kn-ΩKn+1 8) Tr.∣ x ∣ₕ

    add-u : (p q : Y) → u (p ∙ q) ≡ u p +ₖ u q
    add-u p q = cong (ΩKn+1→Kn 8) (congFunct Tr.∣_∣ₕ p q) ∙ ΩKn+1→Kn-hom 8 _ _

module On (h : Projection) where
  module Test = L.On 14 (S₊∙ 8) h
  C = P.cofib (fst h)
  α = Hopfα 6 h
  private
    low = HIPSphereCohomIso 6 h
    abstract
      bottom : (n : ℕ) → ST.∣ (λ x → u (fst (Test.power n) x)) ∣₂ ≡
        Iso.fun low (pos n ℤ[ coHomGr 8 C ]· α)
      bottom 0 = cong ST.∣_∣₂ (funExt λ _ → ΩKn+1→Kn-refl 8)
      bottom (suc n) = cong ST.∣_∣₂ (funExt λ x → add-u _ _ ∙ cong₂ _+ₖ_ (unit x) refl)
        ∙ cong (ST.∣ Tr.∣_∣ₕ ∣₂ +ₕ_) (bottom n) ∙ sym (restrict α (pos n ℤ[ coHomGr 8 C ]· α))
        where
        restrict : (v w : coHom 8 C) →
          Iso.fun low (v +ₕ w) ≡ Iso.fun low v +ₕ Iso.fun low w
        restrict = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)
  abstract
    coordinate : (n : ℕ) (e : Test.Extension n) →
      ST.∣ (λ x → u (fst e x)) ∣₂ ≡ pos n ℤ[ coHomGr 8 C ]· α
    coordinate n (r , p) = sym (Iso.ret low _) ∙ cong (Iso.inv low)
      (cong ST.∣_∣₂ (funExt (λ x → cong u (p x))) ∙ bottom n) ∙ Iso.ret low _

  module With (T : Pointed₀) (f : coHomK 8 → typ (Ω T))
    (add : (x y : coHomK 8) → f (x +ₖ y) ≡ f x ∙ f y)
    (vanish : (p : Y) → f (u p) ≡ refl) where
    private
      op = Action.operation 8 T f add C
      B = Coefficients T C
    value = fst op α
    abstract
      kills : (n : ℕ) → Test.Null n → pos n ℤ[ B ]· value ≡ GroupStr.1g (snd B)
      kills n z = PT.rec (ST.squash₂ _ _)
        (λ e → sym (homPresℤ· op α (pos n)) ∙ cong (fst op) (sym (coordinate n e))
          ∙ cong ST.∣_∣₂ (cong funExt (funExt λ x → vanish (fst e x))))
        (Test.null→extension n z)
