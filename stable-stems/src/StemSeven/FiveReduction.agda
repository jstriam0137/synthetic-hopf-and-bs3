{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveReduction where

-- The coefficient object for a degree-16 operation, presented as a
-- loop space. Reduction kills five and is additive before truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (congFunct)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import StemSeven.LoopCoefficient using (null-loop)

five : {n : ℕ} → coHomK n → coHomK n
five x = x +ₖ (x +ₖ (x +ₖ (x +ₖ x)))

K = coHomK 17
C = P.cofib (five {17})
Z = Tr.∥ C ∥ 19
ρ : K → Z
ρ x = Tr.∣ P.inr x ∣ₕ
T : Pointed₀
T = Z , ρ (0ₖ 17)

high : isConnectedFun 17 (five {17})
high = isConnectedFunCancel' five (λ _ → tt) 17
  (isConnected→isConnectedFun 18 (isConnectedKn 16))
  (isConnected→isConnectedFun 17 (isConnectedSubtr 17 1 (isConnectedKn 16)))

connected : isConnected 18 Z
connected = isOfHLevelRetractFromIso 0 (invIso (Tr.truncOfTruncIso 18 1))
  (isConnectedCofib 16 high)

truncated : isOfHLevel 19 Z
truncated = Tr.isOfHLevelTrunc _

private
  j = Kn→ΩKn+1 16
  seam : (x : K) → Tr.∣ P.inl tt ∣ₕ ≡ ρ (five x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : K) → ρ (five x) ≡ pt T
  nil x = sym (seam x) ∙ seam (0ₖ 17)

  abstract
    cons : (x y : coHomK 16) → j (x +ₖ y) ≡ cong₂ _+ₖ_ (j x) (j y)
    cons x y = Kn→ΩKn+1-hom 16 x y ∙ ∙≡+₂ 15 (j x) (j y)
    preserves : (x : coHomK 16) → j (five x) ≡ cong five (j x)
    preserves x = cons x _ ∙ cong (cong₂ _+ₖ_ (j x)) (cons x _
      ∙ cong (cong₂ _+ₖ_ (j x)) (cons x _ ∙ cong (cong₂ _+ₖ_ (j x)) (cons x x)))

reduce : coHomK 16 → typ (Ω T)
reduce x = cong ρ (j x)

abstract
  add : (x y : coHomK 16) → reduce (x +ₖ y) ≡ reduce x ∙ reduce y
  add x y = cong (cong ρ) (Kn→ΩKn+1-hom 16 x y) ∙ congFunct ρ (j x) (j y)

  kill : (x : coHomK 16) → reduce (five x) ≡ refl
  kill x = cong (cong ρ) (preserves x) ∙ null-loop (λ y → ρ (five y)) (pt T) nil _ (j x)
