{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackClass where

-- The difference between two homotopies to an Eilenberg–Mac Lane
-- space. Endpoints and homotopies may be unpointed. In positive
-- degree the difference is naturally a reduced cohomology class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (coHomRedGr; coHomFun∙; coHom≅coHomRed; 0ₕ∙; _+ₕ∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM-gen; ΩEM+1→EM-gen-refl; ΩEM+1→EM-gen-hom; isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; -ₖ_; -0ₖ; rUnitₖ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open IsGroupHom

module At (G : AbGroup ℓ-zero) (k : ℕ) where
  n = suc k
  A = EM G n
  B = EM G (suc n)
  H : Pointed₀ → AbGroup ℓ-zero
  H X = coHomRedGr n G X

  -- This convention reads the extra loop appended to the second path.
  δ : {x y : B} → (p q : x ≡ y) → A
  δ {y = y} p q = ΩEM+1→EM-gen n y (sym p ∙ q)

  abstract
    same : {x y : B} (p : x ≡ y) → δ p p ≡ 0ₖ n
    same {y = y} p = cong (ΩEM+1→EM-gen n y) (lCancel p) ∙ ΩEM+1→EM-gen-refl n y

    combine : {x y : B} (p q r : x ≡ y) → δ p r ≡ δ p q +ₖ δ q r
    combine {y = y} p q r = cong (ΩEM+1→EM-gen n y) (sym
      (sym (assoc (sym p) q (sym q ∙ r)) ∙ cong (sym p ∙_)
        (assoc q (sym q) r ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r))))
      ∙ ΩEM+1→EM-gen-hom n y (sym p ∙ q) (sym q ∙ r)

    prefix : {x y z : B} (t : x ≡ y) (p q : y ≡ z) → δ (t ∙ p) (t ∙ q) ≡ δ p q
    prefix {x} {y} {z} t = J (λ w a → (p q : w ≡ z) → δ (a ∙ p) (a ∙ q) ≡ δ p q)
      (λ p q → cong₂ δ (sym (lUnit p)) (sym (lUnit q))) t

    suffix : {x y z : B} (p q : x ≡ y) (t : y ≡ z) → δ (p ∙ t) (q ∙ t) ≡ δ p q
    suffix p q = J (λ w a → δ (p ∙ a) (q ∙ a) ≡ δ p q)
      (cong₂ δ (sym (rUnit p)) (sym (rUnit q)))

  class : (X : Pointed₀) → (typ X → A) → fst (H X)
  class X f = fst (fst (coHom≅coHomRed k G X)) ∣ f ∣₂

  abstract
    pointed : (X : Pointed₀) (f : X →∙ EM∙ G n) → class X (fst f) ≡ ∣ f ∣₂
    pointed X f = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n)
      (funExt λ x → cong (fst f x +ₖ_) (cong -ₖ_ (snd f) ∙ -0ₖ n) ∙ rUnitₖ n (fst f x)))

    natural : {X Y : Pointed₀} (u : X →∙ Y) (f : typ Y → A) →
      class X (λ x → f (fst u x)) ≡ coHomFun∙ n u (class Y f)
    natural u f = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n)
      (funExt λ x → cong (f (fst u x) +ₖ_) (cong -ₖ_ (cong f (snd u)))))

  module On (X : Pointed₀) where
    Track : (f g : typ X → B) → Type
    Track f g = (x : typ X) → f x ≡ g x

    difference : {f g : typ X → B} → Track f g → Track f g → fst (H X)
    difference p q = class X (λ x → δ (p x) (q x))

    abstract
      zero : {f g : typ X → B} (p : Track f g) → difference p p ≡ 0ₕ∙ n
      zero p = cong (class X) (funExt λ x → same (p x)) ∙ pointed X (const∙ _ _)

      sum : {f g : typ X → B} (p q r : Track f g) →
        difference p r ≡ difference p q +ₕ∙ difference q r
      sum p q r = cong (class X) (funExt λ x → combine (p x) (q x) (r x))
        ∙ pres· (snd (coHom≅coHomRed k G X)) ∣ (λ x → δ (p x) (q x)) ∣₂ ∣ (λ x → δ (q x) (r x)) ∣₂

      before : {f g h : typ X → B} (t : Track f g) (p q : Track g h) →
        difference (λ x → t x ∙ p x) (λ x → t x ∙ q x) ≡ difference p q
      before t p q = cong (class X) (funExt λ x → prefix (t x) (p x) (q x))

      after : {f g h : typ X → B} (p q : Track f g) (t : Track g h) →
        difference (λ x → p x ∙ t x) (λ x → q x ∙ t x) ≡ difference p q
      after p q t = cong (class X) (funExt λ x → suffix (p x) (q x) (t x))
