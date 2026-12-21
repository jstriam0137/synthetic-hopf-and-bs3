{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeSquareTransfer where

-- Detect a Steenrod square on a pair of successive cells. Pullback
-- must be onto in the input degree and injective in the output degree.
-- The two attaching maps may have the same source and target dimension.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Empty as Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import FourCell using (module At)
open IsGroupHom

H : ℕ → Pointed₀ → Type₀
H d X = coHomRed d ℤ/2 X

EmptyAt : ℕ → Pointed₀ → Type₀
EmptyAt d X = (x : H d X) → x ≡ 0ₕ∙ d

Detects : (d i : ℕ) → Pointed₀ → Type₀
Detects d i X = (x : H d X) → SqRed⁺ d i x ≡ 0ₕ∙ (d + i) → x ≡ 0ₕ∙ d

Null : (d : ℕ) {X Y : Pointed₀} → (X →∙ Y) → Type₀
Null d {Y = Y} a = (x : H d Y) → coHomFun∙ d a x ≡ 0ₕ∙ d

private
  separate : {A : Type₀} → A ≃ Fin 2 → (a b : A) → ¬ (¬ (a ≡ b)) → a ≡ b
  separate c a b nn with discreteFin (fst c a) (fst c b)
  ... | yes eq = sym (retEq c a) ∙ cong (invEq c) eq ∙ retEq c b
  ... | no ne = Empty.rec (nn (λ p → ne (cong (fst c) p)))

abstract
  bottom : (m n i : ℕ) (above : 2 + m ≤ suc n) (bound : i ≤ 2 + m)
    (h : S₊∙ (suc n) →∙ S₊∙ (2 + m)) → EmptyAt (suc m) (S₊∙ (suc n)) →
    T.∥ Witness (PointedArrow.Cofiber h) (2 + m) i bound ∥₁ →
    Detects (2 + m) i (PointedArrow.Cofiber h)
  bottom m n i above bound h gap w x z = At.restrict-inj h (suc m) gap x
    (separate (fst (Parity.Sphere.coefficient m)) (coHomFun∙ (2 + m) (PointedArrow.quotient h) x)
      (0ₕ∙ (2 + m)) λ nz → T.rec isProp⊥ (λ v → Detect.At.detects m n i above bound h v x nz z) w)

  restrict : (d i : ℕ) {X Y : Pointed₀} (v : X →∙ Y) →
    EmptyAt d X → Detects (suc d) i Y → Detects (suc d) i (PointedArrow.Cofiber v)
  restrict d i {Y = Y} v gap detects x z = At.restrict-inj v d gap x (detects _
    (sym (SqRed⁺-natural (suc d) i q x)
      ∙ cong (coHomFun∙ (suc d + i) q) z ∙ pres1 (snd (coHomHom∙ (suc d + i) q))))
    where
    q : Y →∙ PointedArrow.Cofiber v
    q = PointedArrow.quotient v

  transfer : (d i : ℕ) {X Y : Pointed₀} (q : Y →∙ X) →
    isSurjective (coHomHom∙ {G = ℤ/2} d q) → isInjective (coHomHom∙ {G = ℤ/2} (d + i) q) →
    Detects d i X → Detects d i Y
  transfer d i q onto mono detects x z = T.rec (ST.squash₂ _ _) (λ { (v , t) →
    sym t ∙ cong (coHomFun∙ d q) (detects v (mono _
      (SqRed⁺-natural d i q v ∙ cong (SqRed⁺ d i) t ∙ z)))
      ∙ pres1 (snd (coHomHom∙ d q)) }) (onto x)

module Pair (m n : ℕ) {B : Pointed₀} (g : S₊∙ (suc m) →∙ B)
  (v : S₊∙ (suc n) →∙ PointedArrow.Cofiber g)
  (h : S₊∙ (suc n) →∙ S₊∙ (2 + m)) (p : connecting∙ (fst g) ∘∙ v ≡ h) where
  private
    d = 2 + m
    e = 2 + n
    q = connecting∙ (fst g)
    module V = PointedArrow v
    module K = PointedArrow h
    module A = LES.Sequence g ℤ/2 (suc m)
    module L = LES.Sequence h ℤ/2 (suc n)
    module M = LES.Sequence v ℤ/2 (suc n)
    module Q = Square.At v h (idfun∙ (S₊∙ (suc n))) q (funExt⁻ (cong fst p))

  comparison = Q.map
  abstract
    upper : EmptyAt e (S₊∙ d) → Null (suc n) v →
      isInjective (coHomHom∙ {G = ℤ/2} e comparison)
    upper gap zero z u = T.rec (ST.squash₂ _ _)
      (λ { (w , eq) → sym eq ∙ cong (fst L.connecting)
        (M.connecting-injective-if-restriction-zero zero w
          (sym (cong (fst M.connecting) (Exact.Functor.identity ℤ/2 (suc n) (S₊∙ (suc n)) w))
            ∙ sym (Q.In.connecting-square ℤ/2 (suc n) w)
            ∙ cong (coHomFun∙ e comparison) eq ∙ u))
         ∙ pres1 (snd L.connecting) })
      (L.kernel-quotient-image-connecting z (gap _))

    lower : EmptyAt d B → EmptyAt (suc m) (S₊∙ (suc n)) → Null d h →
      isSurjective (coHomHom∙ {G = ℤ/2} d comparison)
    lower gap before zero z = T.rec T.squash₁ step
      (A.kernel-quotient-image-connecting (coHomFun∙ d V.quotient z) (gap _))
      where
      step : (Σ[ t ∈ H (suc m) (S₊∙ (suc m)) ] fst A.connecting t ≡ coHomFun∙ d V.quotient z)
        → T.∥ Σ[ w ∈ H d K.Cofiber ] coHomFun∙ d comparison w ≡ z ∥₁
      step (t , r) = T.map (λ { (w , a) → w ,
        isInjective→isMono (coHomHom∙ d V.quotient) (At.restrict-inj v (suc m) before)
          (Exact.Functor.compose ℤ/2 d V.quotient comparison w
            ∙ Exact.Functor.homotopy ℤ/2 d (comparison ∘∙ V.quotient) (K.quotient ∘∙ q) (λ _ → refl) w
            ∙ sym (Exact.Functor.compose ℤ/2 d q K.quotient w)
            ∙ cong (coHomFun∙ d q) a ∙ r) })
        (Exact.Exact.kernel-to-image h ℤ/2 d (fst A.S.up t) (zero _))
