{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.LeftSphereCupRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (subst⁻; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙; ⋀CommIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.GradedSphericalOperation as Tag
import HopfInvariantOne.Continuation.ReducedExternalCupSymmetry as Exchange
import HopfInvariantOne.Continuation.SphericalSlantPullback as Right

private
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  cast : (X : Pointed₀) {n m : ℕ} (p : n ≡ m) (x : H X n) → subst (H X) p x ≡ reduced-degree-map {A = X} p x
  cast X {n} = J (λ m p → (x : H X n) → subst (H X) p x ≡ reduced-degree-map {A = X} p x)
    (λ x → substRefl {B = H X} {x = n} x ∙ sym (Tag.Tagged.refl-map X n x))

  twice : (A B : Pointed₀) (d : ℕ) (z : H (A ⋀∙ B) d) →
    coHomFun∙ d (⋀comm→∙ {A = A} {B = B}) (coHomFun∙ d ⋀comm→∙ z) ≡ z
  twice A B d z = P.compose ⋀comm→∙ ⋀comm→∙ z
    ∙ P.homotopy (⋀comm→∙ ∘∙ ⋀comm→∙) (idfun∙ (A ⋀∙ B)) (Iso.ret ⋀CommIso) z ∙ P.identity _ z
    where module P = Exact.Functor ℤ/2 d

module At (X : Pointed₀) (p q : ℕ) where
  private
    S = S₊∙ p
    Z = S ⋀∙ X
    e = +-comm p q
    module R = Right.At X q p
    exchange : H Z (p + q) → H (X ⋀∙ S) (q + p)
    exchange u = coHomFun∙ (q + p) ⋀comm→∙ (subst (H Z) e u)
    inject : (u v : H Z (p + q)) → exchange u ≡ exchange v → u ≡ v
    inject u v h = sym (subst⁻Subst (H Z) e u) ∙ cong (subst⁻ (H Z) e)
      (sym (twice S X (q + p) (subst (H Z) e u)) ∙ cong (coHomFun∙ (q + p) ⋀comm→∙) h ∙ twice S X (q + p) (subst (H Z) e v))
      ∙ subst⁻Subst (H Z) e v
  cup : H X q → H Z (p + q)
  cup x = Cup.At.cross S X p q (Gen.Top.generator p) x
  read : H Z (p + q) → H X q
  read z = R.read (exchange z)
  private
    swap-cup : (x : H X q) → exchange (cup x) ≡ R.sphere-cross x
    swap-cup x = cong (coHomFun∙ (q + p) ⋀comm→∙) (cast Z e (cup x) ∙ Exchange.At.cross S X p q (Gen.Top.generator p) x)
      ∙ twice X S (q + p) (R.sphere-cross x)
  abstract
    section : (x : H X q) → read (cup x) ≡ x
    section x = cong R.read (swap-cup x) ∙ R.section x
    expansion : (z : H Z (p + q)) → z ≡ cup (read z)
    expansion z = inject z _ (R.expansion (exchange z) ∙ sym (swap-cup (read z)))

module Pullback {X Y : Pointed₀} (f : X →∙ Y) (p q : ℕ) where
  private
    S = S₊∙ p
    module A = At X p q
    module B = At Y p q
    g = idfun∙ S ⋀→∙ f
  abstract
    natural : (z : H (S ⋀∙ Y) (p + q)) → A.read (coHomFun∙ (p + q) g z) ≡ coHomFun∙ q f (B.read z)
    natural z = cong A.read (cong (coHomFun∙ (p + q) g) (B.expansion z)
      ∙ Cup.Pullback.natural (idfun∙ S) f p q (Gen.Top.generator p) (B.read z)
      ∙ cong (λ x → Cup.At.cross S X p q x (coHomFun∙ q f (B.read z)))
        (Exact.Functor.identity ℤ/2 p S (Gen.Top.generator p)))
      ∙ A.section (coHomFun∙ q f (B.read z))
