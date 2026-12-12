{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SeventhLoops where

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
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)

L = typ (Ω (S₊∙ 7))
power : ℕ → L → L
power 0 u = refl
power (suc k) u = u ∙ power k u

private
  loose : (v : L) → PT.∥ v ≡ refl ∥₁
  loose v = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 5 (isConnectedPathSⁿ 6 (ptSn 7) (ptSn 7))) v refl))

module Sphere (k : ℕ) (f : S₊ (suc k) → L) where
  private
    center = f (ptSn (suc k))
    based : S₊∙ (suc k) →∙ Ω (S₊∙ 7)
    based = (λ x → f x ∙ sym center) , rCancel center

    susp = botᵣIso {A = S₊∙ 6} (suc k)
    adj = Iso.inv susp
    r = Iso.fun susp based

  value : π' (suc (suc k)) (S₊∙ 7)
  value = ST.∣ r ∣₂

  Null : ℕ → Type₀
  Null d = pos d ℤ[ π'Gr (suc k) (S₊∙ 7) ]· value ≡ 1π' (suc (suc k))

  private
    zero-loop : (x : S₊ (suc k)) → fst (adj (const∙ _ _)) x ≡ refl
    zero-loop x i = doubleCompPath-filler refl refl refl (~ i)

    module Choose (c : center ≡ refl) where
      single : (x : S₊ (suc k)) → fst (adj r) x ≡ f x
      single x = cong (λ g → fst g x) (Iso.ret susp based)
        ∙ cong (λ y → f x ∙ sym y) c ∙ sym (rUnit (f x))

      read : (d : ℕ) (x : S₊ (suc k)) → fst (adj (pinchMultiple d r)) x ≡ power d (f x)
      read 0 = zero-loop
      read (suc d) x = cong (λ g → fst g x) (hom-botᵣ⁻ {A = S₊∙ 6} (suc k) r (pinchMultiple d r))
        ∙ cong₂ _∙_ (single x) (read d x)

  abstract
    to-null : (d : ℕ) → Null d → PT.∥ ((x : S₊ (suc k)) → power d (f x) ≡ refl) ∥₁
    to-null d eq = PT.map2 (λ c p x →
      sym (Choose.read c d x) ∙ cong (λ g → fst (adj g) x) p ∙ zero-loop x)
      (loose center) (Iso.fun ST.PathIdTrunc₀Iso (sym (pinchMultiple-class (suc k) d r) ∙ eq))

    from-null : (d : ℕ) → ((x : S₊ (suc k)) → power d (f x) ≡ refl) → Null d
    from-null d null = PT.rec (ST.squash₂ _ _) (λ c → pinchMultiple-class (suc k) d r
      ∙ cong ST.∣_∣₂ (sym (Iso.sec susp _) ∙ cong (Iso.fun susp)
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          Choose.read c d x ∙ null x ∙ sym (zero-loop x))) ∙ Iso.sec susp _))
      (loose center)

private
  module At (k : ℕ) where
    X = S₊ (suc k)
    o = ptSn (suc k)
    a = botᵣIso {A = S₊∙ 6} (suc k)
    adj = Iso.inv a
    b : (X → L) → S₊∙ (suc k) →∙ Ω (S₊∙ 7)
    b f = (λ x → f x ∙ sym (f o)) , Cubical.Foundations.GroupoidLaws.rCancel (f o)
    p : (X → L) → S₊∙ (suc (suc k)) →∙ S₊∙ 7
    p f = Iso.fun a (b f)

    single : (f : X → L) → f o ≡ refl → (x : X) → fst (adj (p f)) x ≡ f x
    single f c x = cong (λ g → fst g x) (Iso.ret a (b f))
      ∙ cong (λ y → f x ∙ sym y) c ∙ sym (rUnit (f x))

    lift-eq : (g h : S₊∙ (suc (suc k)) →∙ S₊∙ 7)
      → ((x : X) → fst (adj g) x ≡ fst (adj h) x) → g ≡ h
    lift-eq g h eq = sym (Iso.sec a g)
      ∙ cong (Iso.fun a) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt eq)) ∙ Iso.sec a h

    abstract
      plus : (f g : X → L) → Sphere.value k (λ x → f x ∙ g x)
        ≡ ·π' (suc k) (Sphere.value k f) (Sphere.value k g)
      plus f g = PT.rec2 (ST.squash₂ _ _) (λ c d → cong ST.∣_∣₂
        (lift-eq (p (λ x → f x ∙ g x)) (∙Π (p f) (p g)) λ x →
          single (λ x → f x ∙ g x) (cong₂ _∙_ c d ∙ sym (rUnit refl)) x
          ∙ sym (cong (λ m → fst m x) (hom-botᵣ⁻ {A = S₊∙ 6} (suc k) (p f) (p g))
            ∙ cong₂ _∙_ (single f c x) (single g d x))))
          (loose (f o)) (loose (g o))

      unit : Sphere.value k (λ _ → refl) ≡ 1π' _
      unit = cong ST.∣_∣₂ (lift-eq (p (λ _ → refl)) (const∙ _ _) λ x →
        single (λ _ → refl) refl x ∙ sym (λ i → doubleCompPath-filler refl refl refl (~ i)))

abstract
  same : (k : ℕ) (f g : S₊ (suc k) → L) → Sphere.value k f ≡ Sphere.value k g →
    PT.∥ ((x : S₊ (suc k)) → f x ≡ g x) ∥₁
  same k f g e = PT.rec2 PT.squash₁ (λ c d → PT.map
    (λ p x → sym (At.single k f c x) ∙ cong (λ z → fst (At.adj k z) x) p
      ∙ At.single k g d x)
    (Iso.fun (ST.PathIdTrunc₀Iso {a = At.p k f} {b = At.p k g}) e))
    (loose (f (ptSn (suc k)))) (loose (g (ptSn (suc k))))

plus : (k : ℕ) (f g : S₊ (suc k) → L) →
  Sphere.value k (λ x → f x ∙ g x) ≡ ·π' (suc k) (Sphere.value k f) (Sphere.value k g)
plus = At.plus

scale : (k n : ℕ) (f : S₊ (suc k) → L) →
  Sphere.value k (power n ∘ f) ≡ pos n ℤ[ π'Gr (suc k) (S₊∙ 7) ]· Sphere.value k f
scale k 0 f = At.unit k
scale k (suc n) f = plus k f (power n ∘ f)
  ∙ cong (·π' (suc k) (Sphere.value k f)) (scale k n f)

module Read (k : ℕ) where
  private
    adj : GroupHom (π'Gr k (Ω (S₊∙ 7))) (π'Gr (suc k) (S₊∙ 7))
    fst adj = ST.map (botᵣ {A = S₊∙ 6} (suc k))
    snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = S₊∙ 6} k f g)))

  module Along (A : Pointed₀) (f : typ A → L) where
    normalize : A →∙ Ω (S₊∙ 7)
    normalize = (λ x → f x ∙ sym (f (pt A))) , Cubical.Foundations.GroupoidLaws.rCancel (f (pt A))
    read = compGroupHom (π'∘∙Hom k normalize) adj

    abstract
      natural : (u : S₊∙ (suc k) →∙ A) →
        Sphere.value k (f ∘ fst u) ≡ fst read ST.∣ u ∣₂
      natural u = cong (fst adj) (cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → cong (λ b → f (fst u x) ∙ sym (f b)) (snd u))))

  abstract
    pointed : (g : S₊∙ (suc k) →∙ Ω (S₊∙ 7)) →
      Sphere.value k (fst g) ≡ ST.∣ botᵣ {A = S₊∙ 6} (suc k) g ∣₂
    pointed g = cong (fst adj) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x → cong (λ b → fst g x ∙ sym b) (snd g) ∙ sym (rUnit (fst g x)))))
