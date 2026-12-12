{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanCoefficient where

-- Period three and inversion on the degree-eight loop coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.Data.Nat.Base
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.JamesModThree using (module Nine)
open import StemSeven.ReducedPower using (eight)
open import StemSeven.LoopCoefficient using (triple; module Down)
open import StemSeven.CubeReduction using (Y)
open import StemSeven.LineCartan using (inject; reduce; plain; add)

c : isConnected 9 (typ eight)
c = isConnectedPath 9 Nine.connected _ _
l : isOfHLevel 10 (typ eight)
l = isOfHLevelPath' 10 Nine.truncated _ _

private
  base : Nine.Z
  base = Tr.∣ P.inl tt ∣ₕ
  seam : (x : coHomK 9) → base ≡ Nine.ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 9) → Nine.ρ (triple x) ≡ pt Y
  nil x = sym (seam x) ∙ seam (0ₖ 9)
  module A = Down 7 Y inject nil

  abstract
    high : isConnectedFun 10 Nine.ρ
    high = isConnectedComp Tr.∣_∣ₕ P.inr 10
      (isConnectedFunSubtr 10 1 _ (elim.isConnectedPrecompose Tr.∣_∣ₕ 11
        (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)))
      (inrConnected 10 (λ _ → tt) Nine.three
        (isConnected→isConnectedFun 10 (isConnectedKn 8)))

    high₈ : isConnectedFun 9 (fst A.op)
    high₈ = subst (isConnectedFun 9) (funExt λ x → sym (A.loop x))
      (isConnectedComp (fst (Ω→ inject)) (Kn→ΩKn+1 8) 9
        (isConnectedΩ→ 9 inject high)
        (isEquiv→isConnected (Kn→ΩKn+1 8) (snd (Kn≃ΩKn+1 {n = 8})) 9))

    exponent : (T : Pointed₀) (level : isOfHLevel 10 (typ (Ω T)))
      (f : coHomK 8 → typ (Ω T)) → isConnectedFun 9 f →
      ((x y : coHomK 8) → f (x +ₖ y) ≡ f x ∙ f y) →
      ((x : coHomK 8) → f (triple x) ≡ refl) →
      (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl
    exponent T level f z a t = Iso.inv (elim.isIsoPrecompose f 9
      (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' 9 level _ _) z)
      (λ x → sym (a x (x +ₖ x) ∙ cong (f x ∙_) (a x x)) ∙ t x)

abstract
  period : (p : typ eight) → p ∙ (p ∙ p) ≡ refl
  period = exponent Y l (fst A.op) high₈ A.add A.three

  reverse : (T : Pointed₀) (n : Cubical.Data.Nat.Base.ℕ) (f : coHomK n → typ (Ω T)) → f (0ₖ n) ≡ refl →
    ((x y : coHomK n) → f (x +ₖ y) ≡ f x ∙ f y) →
    (x : coHomK n) → f (-ₖ x) ≡ sym (f x)
  reverse T n f z a x = sym (compPathl-cancel (sym (f x)) (f (-ₖ x)))
    ∙ cong (sym (f x) ∙_) (sym (a x (-ₖ x)) ∙ cong f (rCancelₖ n x) ∙ z) ∙ sym (rUnit (sym (f x)))

  signed : (x : coHomK 8) → reduce (-ₖ x) ≡ sym (reduce x)
  signed = reverse Y 8 reduce (sym (A.loop (0ₖ 8) ∙ plain (0ₖ 8)) ∙ snd A.op) add
