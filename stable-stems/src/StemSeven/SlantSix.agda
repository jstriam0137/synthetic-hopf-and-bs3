{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SlantSix where

-- Restrict a reduced product along S⁶, retaining the second factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; Square→compPath)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.HITs.S1 using (loop; base)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.LoopCoefficient using (null-loop)
open import StemSeven.PowerCoefficients
open import StemSeven.TenCoefficient

private
  abstract
    common : (n : ℕ) (Y : Type₀) (f : S₊ (suc (suc n)) → Y) (b : Y) →
      ((x : S₊ (suc (suc n))) → f x ≡ b) →
      (x : S₊ (suc n)) → cong f (merid x) ≡ cong f (merid (ptSn (suc n)))
    common n Y f b h x = sym (compPathr-cancel (sym (h south)) _)
      ∙ cong (_∙ sym (h south)) (p x ∙ sym (p (ptSn (suc n)))) ∙ compPathr-cancel (sym (h south)) _
      where
      p : (z : S₊ (suc n)) → cong f (merid z) ∙ h south ≡ h north ∙ refl
      p z = Square→compPath {p = cong f (merid z)} {q = refl} {r = h north} {s = h south}
        (λ i → h (merid z i))

  k : ℕ → ℕ
  k n = suc (suc (n + 5))
  cup : (n : ℕ) → S₊ (suc n) → coHomK 6 → coHomK (k n)
  cup n x v = _⌣ₖ_ {n = suc n} {m = 6} Tr.∣ x ∣ₕ v

  module At (n : ℕ) (T : Pointed₀) (f : coHomK-ptd (suc (k n)) →∙ T)
    (g : coHomK-ptd (k n) →∙ Ω T)
    (a : (x : coHomK (k n)) → fst g x ≡ fst (Ω→ f) (Kn→ΩKn+1 (k n) x))
    (v : coHomK 6) where
    F : S₊ (suc (suc n)) → typ T
    F x = fst f (cup (suc n) x v)
    G : S₊ (suc n) → typ (Ω T)
    G x = fst g (cup n x v)
    abstract
      down : (b : typ T) → ((x : S₊ (suc (suc n))) → F x ≡ b) →
        (x : S₊ (suc n)) → G x ≡ G (ptSn (suc n))
      down b p x = a (cup n x v) ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f)
        (common n _ F b p x) ∙ sym (a (cup n (ptSn (suc n)) v))

      next : (z : cup n (ptSn (suc n)) v ≡ 0ₖ (k n)) →
        ((x : S₊ (suc (suc n))) → F x ≡ pt T) →
        (x : S₊ (suc n)) → G x ≡ refl
      next z p x = down (pt T) p x ∙ cong (fst g) z ∙ snd g

  module Last (T : Pointed₀) (g : coHomK-ptd 7 →∙ T)
    (h : coHomK-ptd 6 →∙ Ω T)
    (b : (x : coHomK 6) → fst h x ≡ fst (Ω→ g) (Kn→ΩKn+1 6 x))
    (v : coHomK 6) where
    G : S₊ 1 → typ T
    G x = fst g (cup 0 x v)
    abstract
      read : ((x : S₊ 1) → G x ≡ pt T) → fst h v ≡ refl
      read p = b v ∙ cong (λ q → sym (snd g) ∙∙ q ∙∙ snd g)
        (null-loop G (pt T) p base loop) ∙ ∙∙lCancel (snd g)

  module A = At 4 T₁₂ D₁₂.op D₁₁.op D₁₁.loop
  module B = At 3 T₁₁ D₁₁.op D₁₀.op D₁₀.loop
  module C = At 2 T₁₀ D₁₀.op D₉.op D₉.loop
  module D = At 1 T₉ D₉.op D₈.op D₈.loop
  module E = At 0 T₈ D₈.op D₇.op D₇.loop

abstract
  down : (v : coHomK 6) → ((x : S₊ 6) → fst D₁₂.op (cup 5 x v) ≡ refl)
    → fst D₆.op v ≡ refl
  down v p = Last.read T₇ D₇.op D₆.op D₆.loop v (E.next v refl
    (D.next v refl (C.next v refl (B.next v refl (A.next v refl p)))))
