{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveExponent where

-- Every degree-sixteen class in the loop coefficient model has
-- exponent five, on spaces of homotopy dimension at most sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.FiveReduction
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.FiveKernel as F

V = typ (Ω T)
conn : isConnected 17 V
conn = isConnectedPath 17 connected _ _
level : isOfHLevel 18 V
level = isOfHLevelPath' 18 truncated _ _

private
  τ : C → Z
  τ = Tr.∣_∣ₕ
  unit-connected : isConnectedFun 19 τ
  unit-connected = elim.isConnectedPrecompose τ 19
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))

abstract
  reduction₁₇ : isConnectedFun 18 ρ
  reduction₁₇ = isConnectedComp τ P.inr 18
    (isConnectedFunSubtr 18 1 τ unit-connected)
    (inrConnected 18 (λ _ → tt) five (isConnected→isConnectedFun 18 (isConnectedKn 16)))

  reduction₁₆ : isConnectedFun 17 reduce
  reduction₁₆ = isConnectedComp (cong ρ) (Kn→ΩKn+1 16) 17
    (isConnectedCong 17 ρ reduction₁₇ {a₀ = 0ₖ 17} {a₁ = 0ₖ 17})
    (isEquiv→isConnected (Kn→ΩKn+1 16) (snd (Kn≃ΩKn+1 {n = 16})) 17)


module For (A : Type₀) (d : Dim.Dimension ℓ-zero 16 A) where
  open F.For A using (B; module H; red; kills)
  private
    abstract
      period : (y : coHom 16 A) → pos 5 ℤ[ B ]· red y ≡ H.1g
      period y = sym (homPresℤ· (F.mod-five A) y (pos 5)) ∙ cong red
        (cong (y +ₕ_) (cong (y +ₕ_) (cong (y +ₕ_) (cong (y +ₕ_)
          (GroupStr.·IdR (snd (coHomGr 16 A)) y))))) ∙ kills y

  abstract
    surjective : (x : fst B) → PT.∥ Σ[ y ∈ coHom 16 A ] red y ≡ x ∥₁
    surjective = ST.elim (λ _ → isProp→isSet PT.squash₁) λ p →
      PT.map (λ s → ST.∣ (λ a → fst (s a)) ∣₂ , cong ST.∣_∣₂ (λ j i a → snd (s a) j i))
        (d (λ a → fiber reduce (λ i → p i a)) (λ a → reduction₁₆ _))

    exponent : (x : fst B) → pos 5 ℤ[ B ]· x ≡ H.1g
    exponent x = PT.rec (H.is-set _ _)
      (λ { (y , e) → cong (pos 5 ℤ[ B ]·_) (sym e) ∙ period y }) (surjective x)
