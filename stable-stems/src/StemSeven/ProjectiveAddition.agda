{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveAddition where

-- Pointwise loop concatenation induces ordinary addition of obstructions.
-- No choice of a basepoint path is retained in the statement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻)
open import StemSeven.ProjectiveExtension

private
  loose : (v : L) → PT.∥ v ≡ refl ∥₁
  loose v = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) v refl))

  module At (k : ℕ) where
    X = S₊ (suc k)
    o = ptSn (suc k)
    a = botᵣIso {A = S₊∙ 2} (suc k)
    adj = Iso.inv a
    b : (X → L) → S₊∙ (suc k) →∙ Ω (S₊∙ 3)
    b f = (λ x → f x ∙ sym (f o)) , Cubical.Foundations.GroupoidLaws.rCancel (f o)
    p : (X → L) → S₊∙ (suc (suc k)) →∙ S₊∙ 3
    p f = Iso.fun a (b f)

    single : (f : X → L) → f o ≡ refl → (x : X) → fst (adj (p f)) x ≡ f x
    single f c x = cong (λ g → fst g x) (Iso.ret a (b f))
      ∙ cong (λ y → f x ∙ sym y) c ∙ sym (rUnit (f x))

    lift-eq : (g h : S₊∙ (suc (suc k)) →∙ S₊∙ 3)
      → ((x : X) → fst (adj g) x ≡ fst (adj h) x) → g ≡ h
    lift-eq g h eq = sym (Iso.sec a g)
      ∙ cong (Iso.fun a) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt eq)) ∙ Iso.sec a h

    abstract
      plus : (f g : X → L) → Sphere.value k (λ x → f x ∙ g x)
        ≡ ·π' (suc k) (Sphere.value k f) (Sphere.value k g)
      plus f g = PT.rec2 (ST.squash₂ _ _) (λ c d → cong ST.∣_∣₂
        (lift-eq (p (λ x → f x ∙ g x)) (∙Π (p f) (p g)) λ x →
          single (λ x → f x ∙ g x) (cong₂ _∙_ c d ∙ sym (rUnit refl)) x
          ∙ sym (cong (λ m → fst m x) (hom-botᵣ⁻ {A = S₊∙ 2} (suc k) (p f) (p g))
            ∙ cong₂ _∙_ (single f c x) (single g d x))))
          (loose (f o)) (loose (g o))

      unit : Sphere.value k (λ _ → refl) ≡ 1π' _
      unit = cong ST.∣_∣₂ (lift-eq (p (λ _ → refl)) (const∙ _ _) λ x →
        single (λ _ → refl) refl x ∙ sym (λ i → doubleCompPath-filler refl refl refl (~ i)))

abstract
  add : (n : ℕ) (f g : CP.HP n → L) → obs n (λ x → f x ∙ g x)
    ≡ ·π' (suc (n + n)) (obs n f) (obs n g)
  add n f g = At.plus (n + n) (f ∘ attach n) (g ∘ attach n)

  zero : (n : ℕ) → obs n (λ _ → refl) ≡ 1π' _
  zero n = At.unit (n + n)

  scale : (n d : ℕ) (f : CP.HP n → L) → obs n (power d ∘ f)
    ≡ pos d ℤ[ π'Gr (suc (n + n)) (S₊∙ 3) ]· obs n f
  scale n 0 f = zero n
  scale n (suc d) f = add n f (power d ∘ f)
    ∙ cong (·π' (suc (n + n)) (obs n f)) (scale n d f)
