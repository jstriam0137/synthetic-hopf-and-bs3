{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MeasuredFibreClass where

-- A transgression can be marked up to the kernel of a prescribed
-- character by evaluating its antecedents on a comparison space.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H; module At)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import StableFiberCohomology as LES
import FibreBoundaryNaturality as Natural
open IsGroupHom
private
  module B = AbGroupStr (snd Scalars)
  module F (d : ℕ) = Exact.Functor ℤ/2 d

module Read {A M : Pointed₀} (d : ℕ) (e : AbGroupHom (H A d) Scalars) (P : Type)
  (yes : T.∥ P ∥₁) (u : P → A →∙ M)
  (same : (p q : P) → T.∥ u p ≡ u q ∥₁) where

  private
    pick : (x : fst (H M d)) → Bool
    pick x = T.rec→Set B.is-set (λ p → fst e (coHomFun∙ d (u p) x))
      (λ p q → T.rec (B.is-set _ _) (cong (λ h → fst e (coHomFun∙ d h x))) (same p q)) yes

    abstract
      value : (x : fst (H M d)) (p : P) → pick x ≡ fst e (coHomFun∙ d (u p) x)
      value x p = cong (T.rec→Set B.is-set (λ a → fst e (coHomFun∙ d (u a) x))
        (λ a b → T.rec (B.is-set _ _) (cong (λ h → fst e (coHomFun∙ d h x))) (same a b)))
        (T.squash₁ yes T.∣ p ∣₁)

  functional : AbGroupHom (H M d) Scalars
  functional = pick , makeIsGroupHom λ x y → T.rec (B.is-set _ _) (λ p →
    value (x +ₕ∙ y) p ∙ cong (fst e) (pres· (snd (coHomHom∙ d (u p))) x y)
      ∙ pres· (snd e) (coHomFun∙ d (u p) x) (coHomFun∙ d (u p) y)
      ∙ cong₂ B._+_ (sym (value x p)) (sym (value y p))) yes

  abstract
    along : {Z : Pointed₀} (p : M →∙ Z) (t : A →∙ Z) →
      ((x : P) → p ∘∙ u x ≡ t) → (z : fst (H Z d)) →
      fst functional (coHomFun∙ d p z) ≡ fst e (coHomFun∙ d t z)
    along p t k z = T.rec (B.is-set _ _) (λ x → value _ x
      ∙ cong (fst e) (F.compose d (u x) p z ∙ cong (λ h → coHomFun∙ d h z) (k x))) yes

record Reading {A V : AbGroup ℓ-zero} (u : AbGroupHom A V) (χ : AbGroupHom A Scalars)
  (constraint : fst V → Type) : Type₁ where
  private module M = AbGroupStr (snd V)
  field
    Family : Type
    exists : T.∥ Family ∥₁
    point : Family → fst V
    bit : Family → Bool
    transgress : (x : Family) → constraint (point x)
    compare : (x y : Family) → T.∥ Σ[ t ∈ fst A ]
      (fst u t ≡ point x M.+ point y) × (fst χ t ≡ bit x B.+ bit y) ∥₁

Mark : {X D Y : Pointed₀} (f : D →∙ Y) (a : D →∙ X) (χ : AbGroupHom (H X 59) Scalars)
  (κ : fst (H Y 60)) → Type₁
Mark f a χ κ = Reading (coHomHom∙ {G = ℤ/2} 59 (a ∘∙ (fst , refl))) χ
  (λ x → Natural.Over.Boundary f 59 x κ)

module On {Z J : Pointed₀} (q : Z →∙ J) (c : isConnected 42 (typ Z)) (k : isConnected 43 (typ J))
  (d : ℕ) (bound : suc d ≤ 82) (t : fst (H J (suc d))) where
  module L = LES.At 40 q c k
  private module R = L.Range ℤ/2 d bound
  module N = Natural.Over q
  open L using (p) public
  M = fiber∙ q
  Family = Σ[ x ∈ fst (H M d) ] N.Boundary d x t

  abstract
    exists : coHomFun∙ (suc d) q t ≡ 0ₕ∙ (suc d) → T.∥ Family ∥₁
    exists h = T.map (λ { (x , e) → x , cong R.High.pull (sym e) ∙ R.boundary x }) (R.realize t h)

    difference : (x y : Family) → T.∥ Σ[ z ∈ fst (H Z d) ] coHomFun∙ d p z ≡ fst x +ₕ∙ fst y ∥₁
    difference (x , u) (y , v) = R.D.kernel-connecting-image-restriction (x +ₕ∙ y)
      (pres· (snd R.D.connecting) x y ∙ cong₂ _+ₕ∙_ (sym u) (sym v) ∙ At.red-two N.E.layer (suc d) (R.High.pull t))

  module Along {X D Y : Pointed₀} (f : D →∙ Y) (a : D →∙ X) (χ : AbGroupHom (H X 59) Scalars)
    (j : X →∙ Z) (b : Y →∙ J) (m : Natural.Map f q (j ∘∙ a) b)
    (e : AbGroupHom (H M d) Scalars) (ys : T.∥ Family ∥₁) where
    private
      module A = Natural.Map m using (h; projects; pulls)
      π : fiber∙ f →∙ X
      π = a ∘∙ (fst , refl)

    make : (S : (T : Pointed₀) → AbGroupHom (H T d) (H T 59)) (w : fst (H J 60))
      (β : (z : Family) → N.Boundary 59 (fst (S M) (fst z)) w)
      (nat : (x : fst (H Z d)) → coHomFun∙ 59 p (fst (S Z) x) ≡ fst (S M) (coHomFun∙ d p x))
      (read : (x : fst (H Z d)) → fst χ (coHomFun∙ 59 j (fst (S Z) x)) ≡ fst e (coHomFun∙ d p x)) →
      {κ : fst (H Y 60)} → coHomFun∙ 60 b w ≡ κ → Mark f a χ κ
    Reading.Family (make S w β nat read eq) = Family
    Reading.exists (make S w β nat read eq) = ys
    Reading.point (make S w β nat read eq) u = coHomFun∙ 59 A.h (fst (S M) (fst u))
    Reading.bit (make S w β nat read eq) u = fst e (fst u)
    Reading.transgress (make S w β nat read eq) u = cong (coHomFun∙ 60 (Natural.Over.E.evaluation f))
      (sym eq) ∙ A.pulls 59 (fst (S M) (fst u)) w (β u)
    Reading.compare (make S w β nat read eq) u v = T.map obtain (difference u v)
      where
      obtain : Σ[ x ∈ fst (H Z d) ] coHomFun∙ d p x ≡ fst u +ₕ∙ fst v →
        Σ[ x ∈ fst (H X 59) ] (coHomFun∙ 59 π x ≡ coHomFun∙ 59 A.h (fst (S M) (fst u)) +ₕ∙
          coHomFun∙ 59 A.h (fst (S M) (fst v))) × (fst χ x ≡ fst e (fst u) B.+ fst e (fst v))
      obtain (x , t) = coHomFun∙ 59 j (fst (S Z) x) ,
        (F.compose 59 π j (fst (S Z) x)
        ∙ F.homotopy 59 (j ∘∙ π) (p ∘∙ A.h) A.projects (fst (S Z) x)
        ∙ sym (F.compose 59 A.h p (fst (S Z) x))
        ∙ cong (coHomFun∙ 59 A.h) (nat x ∙ cong (fst (S M)) t ∙ pres· (snd (S M)) (fst u) (fst v))
        ∙ pres· (snd (coHomHom∙ 59 A.h)) (fst (S M) (fst u)) (fst (S M) (fst v))) ,
        (read x ∙ cong (fst e) t ∙ pres· (snd e) (fst u) (fst v))
