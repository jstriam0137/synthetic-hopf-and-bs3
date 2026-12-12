{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeSuspension where

-- A retraction of integral cohomology suspension preserving tripling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import StemSeven.LoopCoefficient using (triple)

Div : {A : Type₀} (n : ℕ) → coHom n A → Type₀
Div {A} n z = PT.∥ Σ[ y ∈ coHom n A ] y +ₕ (y +ₕ y) ≡ z ∥₁

module On (n : ℕ) (A : Type₀) where
  k = suc n
  K = coHomK (suc k)
  up : (A → coHomK k) → Susp A → K
  up f north = 0ₖ _
  up f south = 0ₖ _
  up f (merid x i) = Kn→ΩKn+1 k (f x) i

  private
    rec : (u v : K) → (A → u ≡ v) → coHom k A
    rec = coHomK-elim k (λ _ → isOfHLevelΠ (suc k) λ _ →
      isOfHLevelΠ (suc k) λ _ → isOfHLevelPlus' {n = n} 2 ST.squash₂)
      (coHomK-elim k (λ _ → isOfHLevelΠ (suc k) λ _ → isOfHLevelPlus' {n = n} 2 ST.squash₂)
        (λ p → ST.∣ (λ x → ΩKn+1→Kn k (p x)) ∣₂))

    read : coHom (suc k) (Susp A) → coHom k A
    read = ST.rec ST.squash₂ (λ g → rec (g north) (g south) (λ x → cong g (merid x)))

    one : (p : 0ₖ (suc k) ≡ 0ₖ (suc k)) →
      ΩKn+1→Kn k (cong triple p) ≡ triple (ΩKn+1→Kn k p)
    one p = cong (ΩKn+1→Kn k)
      (sym (∙≡+₂ n p (p ∙ p) ∙ cong (cong₂ _+ₖ_ p) (∙≡+₂ n p p)))
      ∙ ΩKn+1→Kn-hom k p (p ∙ p) ∙ cong (ΩKn+1→Kn k p +ₖ_) (ΩKn+1→Kn-hom k p p)

    times : (u v : K) (p : A → u ≡ v) → rec (triple u) (triple v) (λ x → cong triple (p x))
      ≡ rec u v p +ₕ (rec u v p +ₕ rec u v p)
    times = coHomK-elim k (λ _ → isProp→isOfHLevelSuc k
      (isPropΠ2 (λ _ _ → ST.squash₂ _ _))) (coHomK-elim k
        (λ _ → isProp→isOfHLevelSuc k (isPropΠ (λ _ → ST.squash₂ _ _)))
        (λ p → cong ST.∣_∣₂ (funExt (λ x → one (p x)))))

    hom : (y : coHom (suc k) (Susp A)) → read (y +ₕ (y +ₕ y)) ≡ read y +ₕ (read y +ₕ read y)
    hom = ST.elim (λ _ → ST.isSetPathImplicit) (λ g → times _ _ (λ x → cong g (merid x)))

  abstract
    down : (f : A → coHomK k) → Div (suc k) ST.∣ up f ∣₂ → Div k ST.∣ f ∣₂
    down f = PT.map λ { (y , e) → read y , sym (hom y) ∙ cong read e
      ∙ cong ST.∣_∣₂ (funExt λ x → Iso.ret (Iso-Kn-ΩKn+1 k) (f x)) }
