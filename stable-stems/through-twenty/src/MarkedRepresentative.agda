{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedRepresentative where

-- Representatives with a prescribed pointwise value of an additive
-- operation after restriction. A character on the source specifies
-- which of two values to use.
open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import PointwiseAdem using (E; add)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
open import R43Fold using (scale)
open IsGroupHom

private module F = AbGroupStr (snd Scalars)

abstract
  split : (m : ℕ) (u : E m) (i j : Bool) →
    add m (scale m u i) (scale m u j) ≡ scale m u (i F.+ j)
  split m u false j = lUnitₖ m _
  split m u true false = rUnitₖ m _
  split m u true true = +ₖ≡id-ℤ/2 m u

module Along {W G : Pointed₀} (f : W →∙ G) (n m : ℕ)
    (op : E n → E m) (zero : op (0ₖ n) ≡ 0ₖ m)
    (linear : (x y : E n) → op (add n x y) ≡ add m (op x) (op y))
    (χ : AbGroupHom (H G n) Scalars) (axis : typ W → E m) where
  value : fst (H G n) → typ W → E m
  value x w = scale m (axis w) (fst χ x)

  Mark : fst (H G n) → Type
  Mark x = Σ[ g ∈ (G →∙ K n) ] (∣ g ∣₂ ≡ x) ×
    ((w : typ W) → op (fst g (fst f w)) ≡ value x w)

  change : {x y : fst (H G n)} → x ≡ y → Mark x → Mark y
  change p (g , a , b) = g , (a ∙ p) , (λ w → b w ∙ cong (λ z → value z w) p)

  abstract
    base : Mark (0ₕ∙ n)
    base = const∙ _ _ , refl , λ w → zero ∙ cong (scale m (axis w)) (sym (pres1 (snd χ)))

    sum : (x y : fst (H G n)) → Mark x → Mark y → Mark (x +ₕ∙ y)
    sum x y (g , p , a) (h , q , b) = ((λ z → add n (fst g z) (fst h z)) ,
      (cong₂ (add n) (snd g) (snd h) ∙ rUnitₖ n _)) ,
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) refl) ∙ cong₂ _+ₕ∙_ p q) ,
      λ w → linear (fst g (fst f w)) (fst h (fst f w)) ∙ cong₂ (add m) (a w) (b w)
        ∙ split m (axis w) (fst χ x) (fst χ y) ∙ cong (scale m (axis w)) (sym (pres· (snd χ) x y))

    give : {x : fst (H G n)} (g : G →∙ K n) → ∣ g ∣₂ ≡ x → (i : Bool) → fst χ x ≡ i →
      ((w : typ W) → op (fst g (fst f w)) ≡ scale m (axis w) i) → Mark x
    give g h i e r = g , h , λ w → r w ∙ cong (scale m (axis w)) (sym e)

  module From {X : Pointed₀} (p : G →∙ X) where
    pull = coHomHom∙ {G = ℤ/2} n p
    P : fst (H X n) → Type
    P x = Mark (fst pull x)
    start : P (0ₕ∙ n)
    start = change (sym (pres1 (snd pull))) base
    plus : (x y : fst (H X n)) → P x → P y → P (x +ₕ∙ y)
    plus x y a b = change (sym (pres· (snd pull) x y)) (sum _ _ a b)
