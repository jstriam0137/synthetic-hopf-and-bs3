{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreObservation where

-- Compare two extensions across any spherical attachment.
-- An observation which vanishes on one extension and is nonzero
-- on the other must be detected on the top sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module SeparateExtensions where
  -- Difference of two extensions across an attaching map. The target
  -- need not be a loop space. The separating map out of the suspension
  -- is chosen before applying the test.
  open import Cubical.Foundations.Path using (PathP≡doubleCompPathʳ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
  open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)

  module For {A B Y : Pointed₀} (f : A →∙ B)
    (u v : cofib∙ (fst f) →∙ Y) (same : (t : typ B) → fst u (inr t) ≡ fst v (inr t)) where
    private
      C = cofib∙ (fst f)
      a = fst u (inl tt)
      b = fst v (inl tt)
      edge : typ A → a ≡ b
      edge x = cong (fst u) (push x) ∙∙ same (fst f x) ∙∙ sym (cong (fst v) (push x))

    difference : Susp∙ (typ A) →∙ Y
    fst difference north = a
    fst difference south = b
    fst difference (merid x i) = edge x i
    snd difference = snd u

    module Test {Z : Pointed₀} (g : Y →∙ Z)
      (null : fst (g ∘∙ difference) ≡ fst (const∙ (Susp∙ (typ A)) Z)) where
      private
        top = cong (fst g) (edge (pt A))

        square : (x : typ A) →
          PathP (λ i → fst (g ∘∙ u) (push x i) ≡ fst (g ∘∙ v) (push x i))
            top (cong (fst g) (same (fst f x)))
        square x = subst (λ p → PathP (λ i → fst (g ∘∙ u) (push x i) ≡ fst (g ∘∙ v) (push x i))
          p (cong (fst g) (same (fst f x)))) compare
          (λ i j → fst g (face i j))
          where
          compare : cong (fst g) (edge x) ≡ top
          compare = subst (λ z → cong z (merid x) ≡ cong z (merid (pt A))) (sym null) refl
          face : PathP (λ i → fst u (push x i) ≡ fst v (push x i)) (edge x) (same (fst f x))
          face = transport (sym (PathP≡doubleCompPathʳ (cong (fst u) (push x)) (edge x)
            (same (fst f x)) (cong (fst v) (push x)))) refl

      homotopy : (x : typ C) → fst (g ∘∙ u) x ≡ fst (g ∘∙ v) x
      homotopy (inl tt) = top
      homotopy (inr y) = cong (fst g) (same y)
      homotopy (push x i) = square x i

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
open import BinaryTowerLES using (V; module SphereDouble; module Op)
open import AdamsDoubleReadout using (module At)

module Cell (k l : ℕ) (g : S₊∙ (2 + l) →∙ S₊∙ (2 + k)) {Y Z : Pointed₀} (p : Z →∙ Y) (b : Y →∙ EM∙ ℤ/2 (3 + l))
  (zero : b ∘∙ p ≡ const∙ _ _) where
  private
    d = 2 + k
    S = S₊∙ d
    module C = PointedArrow g
      using (Cofiber; quotient; specified-extension; specified-extension-codomain)
    module H = At (suc l) using (Hit)

  module Test (w : C.Cofiber →∙ Y) (live : ¬ (ST.∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ _)) where
    bottom : π' d Y
    bottom = ST.∣ w ∘∙ C.quotient ∣₂

    private
      compare : (u : C.Cofiber →∙ Z) (same : p ∘∙ (u ∘∙ C.quotient) ≡ w ∘∙ C.quotient) →
        H.Hit Y ST.∣ b ∣₂
      compare u e = T.∣ R.difference , detect ∣₁
        where
        module R = SeparateExtensions.For g w (p ∘∙ u) (λ t → sym (cong (λ h → fst h t) e))

        detect : ¬ (ST.∣ b ∘∙ R.difference ∣₂ ≡ 0ₕ∙ _)
        detect z = live (T.rec (ST.squash₂ _ _) (λ t →
          cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (3 + l))
            (funExt (R.Test.homotopy b (cong fst t))) ∙ sym (∘∙-assoc b p u)
            ∙ cong (_∘∙ u) zero ∙ →∙Homogeneous≡ (isHomogeneousEM (3 + l)) refl))
          (Iso.fun ST.PathIdTrunc₀Iso z))

    abstract
      extension : (v : S →∙ Z) → ST.∣ v ∘∙ g ∣₂ ≡ 1π' (2 + l) →
        ST.∣ p ∘∙ v ∣₂ ≡ bottom → H.Hit Y ST.∣ b ∣₂
      extension v order e = T.rec T.squash₁ (λ a → T.rec T.squash₁ (λ t →
        compare (C.specified-extension v a) (cong (p ∘∙_) (C.specified-extension-codomain v a) ∙ t))
          (Iso.fun ST.PathIdTrunc₀Iso e))
        (Iso.fun ST.PathIdTrunc₀Iso order)

module For (k : ℕ) {Y Z : Pointed₀} (p : Z →∙ Y) (b : Y →∙ EM∙ ℤ/2 (3 + k))
  (zero : b ∘∙ p ≡ const∙ _ _) where
  private
    d = 2 + k
    S = S₊∙ d
    two = Sphere.Initial.twice k
    module C = PointedArrow two using (Cofiber)
    module H = At (suc k) using (Hit)
    module A = Op (V (suc k) Z) using (1g; twice)

  module Test (w : C.Cofiber →∙ Y) (live : ¬ (ST.∣ b ∘∙ w ∣₂ ≡ 0ₕ∙ _)) where
    module R = Cell.Test k k two p b zero w live using (bottom; extension)
    open R public using (bottom)

    abstract
      hit : (x : π' d Z) → A.twice x ≡ A.1g → fst (π'∘∙Hom (suc k) p) x ≡ bottom →
        H.Hit Y ST.∣ b ∣₂
      hit = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
        (λ v order → R.extension v (cong ST.∣_∣₂ (SphereDouble.double k v) ∙ order))
