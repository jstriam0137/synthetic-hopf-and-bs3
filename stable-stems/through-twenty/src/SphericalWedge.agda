{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalWedge where

-- Sums of spherical maps factor through a wedge of factorizations.
-- This preserves gaps in reduced cohomology and triviality of pullback
-- in the sphere degree, uniformly for all coefficient groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ∨→∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂; elim)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (∙Π; ·π'; π'-lUnit; π'∘∙Hom)
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheory)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES)

module Over (G : AbGroup ℓ-zero) where
  Gap : (n : ℕ) (A : Pointed₀) → Type₀
  Gap n A = (x : coHomRed n G A) → x ≡ 0ₕ∙ n

  Null : (n : ℕ) {A B : Pointed₀} → (A →∙ B) → Type₀
  Null n {B = B} a = (x : coHomRed n G B) → coHomFun∙ n a x ≡ 0ₕ∙ n

  abstract
    gap : (n : ℕ) {A B : Pointed₀} → Gap n A → Gap n B → Gap n (A ⋁∙ₗ B)
    gap n {A} {B} l r x = sym (retEq e x)
      ∙ cong (invEq e) (ΣPathP ((l _ ∙ sym (l _)) , (r _ ∙ sym (r _)))) ∙ retEq e _
      where
      e : coHomRed n G (A ⋁∙ₗ B) ≃ (coHomRed n G A × coHomRed n G B)
      e = fst (coHomTheory.BinaryWedge (satisfies-ES G) (pos n) {A = A} {B = B})

module Sum (n : ℕ) {A B : Pointed₀}
  (a : S₊∙ (suc n) →∙ A) (b : S₊∙ (suc n) →∙ B) where
  W = A ⋁∙ₗ B
  l : A →∙ W
  l = inl , refl
  r : B →∙ W
  r = inr , sym (push tt)

  add : S₊∙ (suc n) →∙ W
  add = ∙Π (l ∘∙ a) (r ∘∙ b)

  abstract
    split : {Y : Pointed₀} (f : W →∙ Y) →
      ∣ f ∘∙ add ∣₂ ≡ ·π' n ∣ (f ∘∙ l) ∘∙ a ∣₂ ∣ (f ∘∙ r) ∘∙ b ∣₂
    split f = IsGroupHom.pres· (snd (π'∘∙Hom n f)) ∣ l ∘∙ a ∣₂ ∣ r ∘∙ b ∣₂
      ∙ cong₂ (·π' n) (cong ∣_∣₂ (sym (∘∙-assoc f l a))) (cong ∣_∣₂ (sym (∘∙-assoc f r b)))

    factors : {Y : Pointed₀} (u : A →∙ Y) (v : B →∙ Y) →
      ∣ ∨→∙ u v ∘∙ add ∣₂ ≡ ·π' n ∣ u ∘∙ a ∣₂ ∣ v ∘∙ b ∣₂
    factors u v = split (∨→∙ u v)
      ∙ cong₂ (·π' n) (cong (λ w → ∣ w ∘∙ a ∣₂) left) (cong (λ w → ∣ w ∘∙ b ∣₂) right)
      where
      left : ∨→∙ u v ∘∙ l ≡ u
      left = ΣPathP (refl , sym (lUnit (snd u)))
      right : ∨→∙ u v ∘∙ r ≡ v
      right = ΣPathP (refl , cong (_∙ snd u) (symDistr (snd u) (sym (snd v)))
        ∙ sym (assoc (snd v) (sym (snd u)) (snd u))
        ∙ cong (snd v ∙_) (lCancel (snd u)) ∙ sym (rUnit (snd v)))

    null : (G : AbGroup ℓ-zero) → Over.Null G (suc n) a → Over.Null G (suc n) b →
      Over.Null G (suc n) add
    null G h k = elim (λ _ → isProp→isSet (squash₂ _ _)) λ f → split f
      ∙ cong₂ (·π' n) (h ∣ f ∘∙ l ∣₂) (k ∣ f ∘∙ r ∣₂) ∙ π'-lUnit n _
