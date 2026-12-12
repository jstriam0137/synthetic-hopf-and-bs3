{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesRestriction where

-- Comparisons on any three successive attachments in dimensions 4,
-- 6 and 8. The last comparison is made only on the nine-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent; five; seven)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.SphereAction public using (plus; scale; module Read)
import StemSeven.NineEight as N

Factor : {A B : Type₀} → (A → B) → ℕ → Type₀
Factor {A} {B} i n = (d : B → L) → ((x : A) → d (i x) ≡ refl) →
  T.∥ Σ[ c ∈ (B → S₊ n) ] Σ[ r ∈ (S₊ n → L) ] ((x : B) → d x ≡ r (c x)) ∥₁

private
  G = π'Gr 9 (S₊∙ 3)
  module H = GroupStr (snd G)

  abstract
    step : {A B : Type₀} (n : ℕ) (i : A → B) → Factor i (suc n)
      → Exponent 2 (π'Gr (suc n) (S₊∙ 3))
      → (f : B → L) → ((z : A) → f (i z) ≡ refl)
      → T.∥ ((v : B) → power 2 (f v) ≡ refl) ∥₁
    step n i fi exp f h = T.rec T.squash₁ (λ { (c , r , eq) → T.map
      (λ p v → cong (power 2) (eq v) ∙ p (c v))
      (Sphere.to-null n r 2 (exp (Sphere.value n r))) }) (fi f h)

    post : (t : S₊ 9 → S₊ 8) (r : S₊ 8 → L) →
      pos 2 ℤ[ G ]· Sphere.value 8 (r ∘ t) ≡ H.1g
    post t r = cong (pos 2 ℤ[ G ]·_) (P.natural u)
      ∙ sym (homPresℤ· P.read ST.∣ u ∣₂ (pos 2))
      ∙ cong (fst P.read) (N.any b ST.∣ u ∣₂) ∙ IsGroupHom.pres1 (snd P.read)
      where
      b : S₊ 8
      b = t (ptSn 9)
      u : S₊∙ 9 →∙ (S₊ 8 , b)
      u = t , refl
      module P = Read.Along 8 (S₊ 8 , b) r

module On {A B C D : Type₀} (i : A → B) (j : B → C) (k : C → D)
  (fi : Factor i 4) (fj : Factor j 6) (fk : Factor k 8) (eta : EtaOnto) where
  private
    line = k ∘ j ∘ i

    fourth : (d : D → L) → ((x : A) → d (line x) ≡ refl) →
      T.∥ ((z : C) → power 4 (d (k z)) ≡ refl) ∥₁
    fourth d eq = T.rec T.squash₁ (λ path → T.map
      (λ p z → sym (power-times 2 2 (d (k z))) ∙ p z)
      (step 5 j fj (seven eta) (power 2 ∘ d ∘ k) path))
      (step 3 i fi five (d ∘ k ∘ j) eq)

  abstract
    eight : (d : D → L) → ((x : A) → d (line x) ≡ refl) → (y : S₊ 9 → D) →
      pos 8 ℤ[ G ]· Sphere.value 8 (d ∘ y) ≡ H.1g
    eight d eq y = multiply G (Sphere.value 8 (d ∘ y)) 2 4
      ∙ cong (pos 2 ℤ[ G ]·_) (sym (scale 8 4 (d ∘ y)))
      ∙ T.rec (H.is-set _ _) (λ h → T.rec (H.is-set _ _)
          (λ { (c , r , p) → cong (λ z → pos 2 ℤ[ G ]· Sphere.value 8 z)
            (funExt (λ x → p (y x))) ∙ post (c ∘ y) r })
          (fk (power 4 ∘ d) h)) (fourth d eq)

    agree : (f g : D → L) → ((x : A) → f (line x) ≡ g (line x)) → (y : S₊ 9 → D) →
      pos 8 ℤ[ G ]· Sphere.value 8 (f ∘ y) ≡ pos 8 ℤ[ G ]· Sphere.value 8 (g ∘ y)
    agree f g on-line y =
      cong (pos 8 ℤ[ G ]·_) (cong (Sphere.value 8) (funExt (λ x → split (y x)))
        ∙ plus 8 (d ∘ y) (g ∘ y))
      ∙ ℤ·isHom (pos 8) (Group→AbGroup G (π'-comm 8)) (Sphere.value 8 (d ∘ y)) (Sphere.value 8 (g ∘ y))
      ∙ cong (H._· (pos 8 ℤ[ G ]· Sphere.value 8 (g ∘ y))) (eight d null y) ∙ H.·IdL _
      where
      d : D → L
      d x = f x ∙ sym (g x)
      split : (x : D) → f x ≡ d x ∙ g x
      split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)
      null : (x : A) → d (line x) ≡ refl
      null x = cong (_∙ sym (g (line x))) (on-line x) ∙ rCancel (g (line x))
