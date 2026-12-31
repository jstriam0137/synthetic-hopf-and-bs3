{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationAction where

-- Action on the actual fourth-stage fibre, with its sign fixed
-- by the negative loop boundary used for the columns.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1-hom)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; commₖ)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion; right-inclusion)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
open import ProbeRotationColumns using (M; d; entry; axis)
import DiagonalRestriction
import ProbeMiddleRotation
import ProbeTailRotation
import MarkedLowStage

sum : typ M → typ M → typ M
sum (a , b , c) (x , y , z) = _+ₖ_ {G = ℤ/2} {n = 52} a x ,
  _+ₖ_ {G = ℤ/2} {n = 53} b y , _+ₖ_ {G = ℤ/2} {n = 54} c z

private
  abstract
    loops : (n : ℕ) (u v : typ (K n)) → cup-loop n (u +ₖ v) ≡ cup-loop n v ∙ cup-loop n u
    loops n u v = cong (cup-loop n) (commₖ n u v)
      ∙ (λ i → fst (cup-loop-standard n i) (v +ₖ u))
      ∙ EM→ΩEM+1-hom n v u
      ∙ sym (cong₂ _∙_ (λ i → fst (cup-loop-standard n i) v) (λ i → fst (cup-loop-standard n i) u))

    off : (k : ℕ) → cup-loop (d k) (pt (K (d k))) ≡
      cup-loop (d k) (pt (K (d k))) ∙ cup-loop (d k) (pt (K (d k)))
    off k = rUnit (cup-loop (d k) (pt (K (d k)))) ∙ cong (cup-loop (d k) (pt (K (d k))) ∙_) (sym (HopfInvariantOne.Geometry.CircleSuspensionStability.cup-loop-zero (d k)))

    each : (i : ℕ) (m n : typ M) →
      cup-loop (d i) (fst (entry i) (sum m n)) ≡
      cup-loop (d i) (fst (entry i) n) ∙ cup-loop (d i) (fst (entry i) m)
    each 2 m n = loops 52 (fst m) (fst n)
    each 3 m n = loops 53 (fst (snd m)) (fst (snd n))
    each 4 m n = loops 54 (snd (snd m)) (snd (snd n))
    each 0 m n = off 0
    each 1 m n = off 1
    each (suc (suc (suc (suc (suc i))))) m n = off (5 + i)

    product : (m n : typ M) → fst axis (sum m n) ≡ fst axis n ∙ fst axis m
    product m n i j r = (each (fst r) m n ∙ sym (cong-∙ (λ t → t r) (fst axis n) (fst axis m))) i j

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (module C)
  open ProbeMiddleRotation.Over X o public using (rotate)
  open ProbeTailRotation.Over X o using (b)
  Y = C.next
  abstract
    left : (y : typ Y) → rotate y (pt M) ≡ y
    left y = ΣPathP (refl , cong (λ z → snd y ∙ sym z) (snd axis) ∙ sym (rUnit (snd y)))

    right : (m : typ M) → rotate (pt Y) m ≡ fst b m
    right m = ΣPathP (refl , sym (symDistr (fst axis m) (sym (snd C.F.q))))

    action : (y : typ Y) (m n : typ M) → rotate (rotate y m) n ≡ rotate y (sum m n)
    action y m n = ΣPathP (refl , sym (assoc (snd y) (sym (fst axis m)) (sym (fst axis n)))
      ∙ cong (snd y ∙_) (sym (symDistr (fst axis n) (fst axis m)) ∙ cong sym (sym (product m n))))

  module On {U : Pointed₀} (g : U →∙ Y) (a : U →∙ M) where
    private
      P = Product∙ U U
      w : P →∙ Y
      fst w t = rotate (fst g (fst t)) (fst a (snd t))
      snd w = cong₂ rotate (snd g) (snd a) ∙ left (pt Y)
      diag : U →∙ P
      diag = (λ x → x , x) , refl
      i = left-inclusion U U
      j = right-inclusion U U
    shift = w ∘∙ diag
    module Given (c : isConnected 42 (typ U)) where
      abstract
        formula : (r : ℕ) (h : 2 + r ≤ 82) (v : fst (H Y r)) →
          coHomFun∙ r shift v ≡ AbGroupStr._+_ (snd (H U r))
            (coHomFun∙ r g v) (coHomFun∙ r a (coHomFun∙ r b v))
        formula r h v = sym (Functor.compose ℤ/2 r diag w v)
          ∙ DiagonalRestriction.At.With.formula U 40 c r h (coHomFun∙ r w v)
          ∙ cong₂ (AbGroupStr._+_ (snd (H U r)))
            (Functor.compose ℤ/2 r i w v ∙ Functor.homotopy ℤ/2 r (w ∘∙ i) g
              (λ x → cong (rotate (fst g x)) (snd a) ∙ left (fst g x)) v)
            (Functor.compose ℤ/2 r j w v ∙ Functor.homotopy ℤ/2 r (w ∘∙ j) (b ∘∙ a)
              (λ x → cong (λ y → rotate y (fst a x)) (snd g) ∙ right (fst a x)) v
              ∙ sym (Functor.compose ℤ/2 r a b v))
