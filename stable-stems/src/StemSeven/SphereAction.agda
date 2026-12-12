{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SphereAction where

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
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; botᵣIso; hom-botᵣ⁻; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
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

plus : (k : ℕ) (f g : S₊ (suc k) → L) →
  Sphere.value k (λ x → f x ∙ g x) ≡ ·π' (suc k) (Sphere.value k f) (Sphere.value k g)
plus = At.plus

scale : (k n : ℕ) (f : S₊ (suc k) → L) →
  Sphere.value k (power n ∘ f) ≡ pos n ℤ[ π'Gr (suc k) (S₊∙ 3) ]· Sphere.value k f
scale k 0 f = At.unit k
scale k (suc n) f = plus k f (power n ∘ f)
  ∙ cong (·π' (suc k) (Sphere.value k f)) (scale k n f)

module Read (k : ℕ) where
  private
    adj : GroupHom (π'Gr k (Ω (S₊∙ 3))) (π'Gr (suc k) (S₊∙ 3))
    fst adj = ST.map (botᵣ {A = S₊∙ 2} (suc k))
    snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = S₊∙ 2} k f g)))

  module Along (A : Pointed₀) (f : typ A → L) where
    normalize : A →∙ Ω (S₊∙ 3)
    normalize = (λ x → f x ∙ sym (f (pt A))) , Cubical.Foundations.GroupoidLaws.rCancel (f (pt A))
    read = compGroupHom (π'∘∙Hom k normalize) adj

    abstract
      natural : (u : S₊∙ (suc k) →∙ A) →
        Sphere.value k (f ∘ fst u) ≡ fst read ST.∣ u ∣₂
      natural u = cong (fst adj) (cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → cong (λ b → f (fst u x) ∙ sym (f b)) (snd u))))

  abstract
    pointed : (g : S₊∙ (suc k) →∙ Ω (S₊∙ 3)) →
      Sphere.value k (fst g) ≡ ST.∣ botᵣ {A = S₊∙ 2} (suc k) g ∣₂
    pointed g = cong (fst adj) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x → cong (λ b → fst g x ∙ sym b) (snd g) ∙ sym (rUnit (fst g x)))))
