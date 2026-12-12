{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SlantReduction where

-- Read a mod-three class on a product with the two-sphere.
-- The meridian and circle restrictions lower the coefficient twice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; Square→compPath)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.S1 using (S¹; loop; base)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn→ΩKn+10ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.LoopCoefficient using (null-loop)
open import StemSeven.PowerCoefficients
open import StemSeven.TenCoefficient

s : S₊ 2 → coHomK 2
s x = Tr.∣ x ∣ₕ

private
  abstract
    common : (Y : Type₀) (f : S₊ 2 → Y) (b : Y) → ((x : S₊ 2) → f x ≡ b) →
      (x : S¹) → cong f (merid x) ≡ cong f (merid base)
    common Y f b h x = sym (compPathr-cancel (sym (h south)) _)
      ∙ cong (_∙ sym (h south)) (p x ∙ sym (p base)) ∙ compPathr-cancel (sym (h south)) _
      where
      p : (z : S¹) → cong f (merid z) ∙ h south ≡ h north ∙ refl
      p z = Square→compPath {p = cong f (merid z)} {q = refl} {r = h north} {s = h south}
        (λ i → h (merid z i))

  module At (n : ℕ) (T : Pointed₀) (f : coHomK-ptd (suc (suc (suc n))) →∙ T)
    (g : coHomK-ptd (suc (suc n)) →∙ Ω T)
    (h : coHomK-ptd (suc n) →∙ Ω (Ω T))
    (a : (x : coHomK (suc (suc n))) → fst g x ≡ fst (Ω→ f) (Kn→ΩKn+1 _ x))
    (b : (x : coHomK (suc n)) → fst h x ≡ fst (Ω→ g) (Kn→ΩKn+1 _ x))
    (v : coHomK (suc n)) where
    F : S₊ 2 → typ T
    F x = fst f (s x ⌣ₖ v)
    cup₁ : S¹ → coHomK (suc (suc n))
    cup₁ x = _⌣ₖ_ {n = 1} {m = suc n} Tr.∣ x ∣ₕ v
    G : S¹ → typ (Ω T)
    G x = fst g (cup₁ x)

    abstract
      down : ((x : S₊ 2) → F x ≡ pt T) → fst h v ≡ refl
      down p = b v ∙ cong (λ q → sym (snd g) ∙∙ q ∙∙ snd g)
        (null-loop G (G base) agree base loop) ∙ ∙∙lCancel (snd g)
        where
        agree : (x : S¹) → G x ≡ G base
        agree x = a (cup₁ x) ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f)
          (common _ F (pt T) p x) ∙ sym (a (0ₖ _))

abstract
  quartic : (v : coHomK 6) → ((x : S₊ 2) → fst D₈.op (s x ⌣ₖ v) ≡ refl)
    → fst D₆.op v ≡ refl
  quartic = At.down 5 T₈ D₈.op D₇.op D₆.op D₇.loop D₆.loop

  quintic : (v : coHomK 8) → ((x : S₊ 2) → fst D₁₀.op (s x ⌣ₖ v) ≡ refl)
    → fst D₈.op v ≡ refl
  quintic = At.down 7 T₁₀ D₁₀.op D₉.op D₈.op D₉.loop D₈.loop
