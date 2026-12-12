{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeAgreement where

-- Two extensions of a fixed lower map differ by a class on the
-- top sphere. Its exponent controls their values on every sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; rUnit; assoc)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (plus; scale)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CircleExponents using (Exponent; seven)
open import StemSeven.JamesThirdStem using (EtaOnto)

private
  G : ℕ → _
  G k = π'Gr (suc k) (S₊∙ 3)
  module A (k : ℕ) = GroupStr (snd (G k))

  module Quotient {X : Type₀} (n : ℕ) (u : S₊ (suc n) → X) (d : P.cofib u → L)
    (h : (z : X) → d (P.inr z) ≡ refl) where
    factor : S₊ (suc (suc n)) → L
    factor north = d (P.inl tt)
    factor south = refl
    factor (merid x i) = (cong d (P.push x) ∙ h (u x)) i

    triangle : (z : P.cofib u) → d z ≡ factor (collapse z)
    triangle (P.inl tt) = refl
    triangle (P.inr z) = h z
    triangle (P.push x i) j = compPath-filler (cong d (P.push x)) (h (u x)) j i

    abstract
      killed : (m : ℕ) → Exponent m (G (suc n)) →
        T.∥ ((z : P.cofib u) → power m (d z) ≡ refl) ∥₁
      killed m exp = T.map (λ p z → cong (power m) (triangle z) ∙ p (collapse z))
        (Sphere.to-null (suc n) factor m (exp (Sphere.value (suc n) factor)))

  module Delta {X : Type₀} (f g : X → L) where
    d : X → L
    d x = f x ∙ sym (g x)

    split : (x : X) → f x ≡ d x ∙ g x
    split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)

    null : (x : X) → f x ≡ g x → d x ≡ refl
    null x p = cong (_∙ sym (g x)) p ∙ rCancel (g x)

    abstract
      decompose : (k : ℕ) (y : S₊ (suc k) → X) →
        Sphere.value k (f ∘ y) ≡ A._·_ k (Sphere.value k (d ∘ y)) (Sphere.value k (g ∘ y))
      decompose k y = cong (Sphere.value k) (funExt (split ∘ y)) ∙ plus k (d ∘ y) (g ∘ y)

      compare : (k m : ℕ) → T.∥ ((z : X) → power m (d z) ≡ refl) ∥₁ →
        (y : S₊ (suc k) → X) →
        pos m ℤ[ G k ]· Sphere.value k (f ∘ y) ≡ pos m ℤ[ G k ]· Sphere.value k (g ∘ y)
      compare k m p y = cong (pos m ℤ[ G k ]·_) (decompose k y)
        ∙ ℤ·isHom (pos m) (Group→AbGroup (G k) (π'-comm k {A = S₊∙ 3}))
          (Sphere.value k (d ∘ y)) (Sphere.value k (g ∘ y))
        ∙ cong (λ z → A._·_ k z (pos m ℤ[ G k ]· Sphere.value k (g ∘ y)))
          (T.rec (ST.squash₂ _ _) (λ h → Sphere.from-null k (d ∘ y) m (h ∘ y)) p)
        ∙ A.·IdL k _

      recover : (k : ℕ) (y : S₊ (suc k) → X) →
        Sphere.value k (f ∘ y) ≡ Sphere.value k (g ∘ y) →
        T.∥ ((x : S₊ (suc k)) → f (y x) ≡ g (y x)) ∥₁
      recover k y eq = T.map (λ h x → split (y x)
        ∙ cong (λ z → z ∙ g (y x)) (rUnit (d (y x)) ∙ h x)
        ∙ sym (Cubical.Foundations.GroupoidLaws.lUnit (g (y x))))
        (Sphere.to-null k (d ∘ y) 1 (A.·IdR k (Sphere.value k (d ∘ y)) ∙ GroupTheory.·CancelR (G k)
          (Sphere.value k (g ∘ y)) (sym (decompose k y) ∙ eq ∙ sym (A.·IdL k (Sphere.value k (g ∘ y))))))

abstract
  general : (n k m : ℕ) → Exponent m (G (suc n)) →
    {X : Type₀} (u : S₊ (suc n) → X) (f g : P.cofib u → L) →
    ((x : X) → f (P.inr x) ≡ g (P.inr x)) → (y : S₊ (suc k) → P.cofib u) →
    pos m ℤ[ G k ]· Sphere.value k (f ∘ y) ≡ pos m ℤ[ G k ]· Sphere.value k (g ∘ y)
  general n k m exp u f g p = Delta.compare f g k m
    (Quotient.killed n u (Delta.d f g) (λ x → Delta.null f g (P.inr x) (p x)) m exp)

  agree : EtaOnto → {X : Type₀} (u : S₊ 5 → X) (f g : P.cofib u → L) →
    ((x : X) → f (P.inr x) ≡ g (P.inr x)) → (y : S₊ 9 → P.cofib u) →
    pos 2 ℤ[ G 8 ]· Sphere.value 8 (f ∘ y) ≡ pos 2 ℤ[ G 8 ]· Sphere.value 8 (g ∘ y)
  agree eta = general 4 8 2 (seven eta)

  along : EtaOnto → (u : S₊ 5 → S₊ 5) (f g : P.cofib u → L) →
    Sphere.value 4 (f ∘ P.inr) ≡ Sphere.value 4 (g ∘ P.inr) → (y : S₊ 9 → P.cofib u) →
    pos 2 ℤ[ G 8 ]· Sphere.value 8 (f ∘ y) ≡ pos 2 ℤ[ G 8 ]· Sphere.value 8 (g ∘ y)
  along eta u f g p y = T.rec (ST.squash₂ _ _) (λ h → agree eta u f g h y)
    (Delta.recover f g 4 P.inr p)

  relation : EtaOnto → (u : S₊ 5 → S₊ 5) (f g : P.cofib u → L) (m n : ℕ) →
    pos m ℤ[ G 4 ]· Sphere.value 4 (f ∘ P.inr) ≡ pos n ℤ[ G 4 ]· Sphere.value 4 (g ∘ P.inr) →
    (y : S₊ 9 → P.cofib u) →
    pos 2 ℤ[ G 8 ]· (pos m ℤ[ G 8 ]· Sphere.value 8 (f ∘ y)) ≡
    pos 2 ℤ[ G 8 ]· (pos n ℤ[ G 8 ]· Sphere.value 8 (g ∘ y))
  relation eta u f g m n p y = cong (pos 2 ℤ[ G 8 ]·_) (sym (scale 8 m (f ∘ y)))
    ∙ along eta u (power m ∘ f) (power n ∘ g)
      (scale 4 m (f ∘ P.inr) ∙ p ∙ sym (scale 4 n (g ∘ P.inr))) y
    ∙ cong (pos 2 ℤ[ G 8 ]·_) (scale 8 n (g ∘ y))
