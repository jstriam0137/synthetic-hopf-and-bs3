{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43Coordinates where

-- The third and fourth rotation entries differ from primary
-- classes by one, respectively two, specified transgressions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import ProbeCalibratedBasis using (Y; top; R)
open import BinarySubspace
import BinaryDetectedSpan
import BinaryAdjoin
open import Cubical.Data.Sum.Base using (inl; inr)
open import ProbeComparisonRanks using (Line)
import ProbeRotationSpan as Span
import StableFiberCohomology as LES
import FibreBoundaryNaturality as Natural
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module Over {D X : Pointed₀} (f : D →∙ Y) (p : D →∙ X)
    (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y)) where
  W = fiber∙ f
  r : W →∙ D
  r = fst , refl
  π = p ∘∙ r
  module A = LES.At 40 f d c
  module N = Natural.Over f

  module AtDegree (n : ℕ) (bound : suc n ≤ 82)
      (onto : isSurjective (coHomHom∙ {G = ℤ/2} n p)) where
    module L = A.Range ℤ/2 n bound
    private module F = Exact.Functor ℤ/2 n using (compose)
    module I = BinaryAdjoin.Image (coHomHom∙ {G = ℤ/2} n π)
    abstract
      reads : (v : fst (H W n)) (z : fst (H Y (suc n))) → N.Boundary n v z → fst L.δ v ≡ z
      reads v z e = cong L.High.down (sym e) ∙ retEq (fst L.High.iso) z

      ker : (v : fst (H W n)) → isInKer L.δ v → has I.space v
      ker v e = T.rec T.squash₁ (λ { (z , s) → T.map
        (λ { (x , t) → x , sym (F.compose r p x) ∙ cong (coHomFun∙ n r) t ∙ s }) (onto z) })
        (L.D.kernel-connecting-image-restriction v
          (sym (L.boundary v) ∙ cong L.High.pull e ∙ pres1 (snd L.High.iso)))

  module With (onto₁ : isSurjective (coHomHom∙ {G = ℤ/2} 53 p))
      (onto₂ : isSurjective (coHomHom∙ {G = ℤ/2} 54 p))
      (test : AbGroupHom (H D 55) Scalars) (live : fst test (coHomFun∙ 55 f Span.A) ≡ true)
      (high : (x : fst (H Y 54)) → coHomFun∙ 54 f x ≡ 0ₕ∙ 54 → Line top x)
      (τ : fst (H W 53)) (ι : fst (H W 54))
      (first : N.Boundary 53 τ top) (second : N.Boundary 54 ι R) where
    private module J = AtDegree 53 (28 , refl) onto₁ using (module I; module L; ker; reads)
    private module K₀ = AtDegree 54 (27 , refl) onto₂ using (module I; module L; ker; reads)
    module P = BinaryAdjoin.Over (At.red-two W 53) J.I.space τ
    module Q = BinaryAdjoin.Over (At.red-two W 54) K₀.I.space (SqRed⁺ 53 1 τ)
      using (generator; include; space)
    module V = BinaryAdjoin.Over (At.red-two W 54) Q.space ι
    private
      abstract
        ker₁ : (x : fst (H W 53)) → isInKer J.L.δ x → has P.space x
        ker₁ x e = P.include x (J.ker x e)
        ker₂ : (x : fst (H W 54)) → isInKer K₀.L.δ x → has V.space x
        ker₂ x e = V.include x (Q.include x (K₀.ker x e))

      module S = BinaryDetectedSpan.Over K₀.L.δ (At.red-two W 54) (At.red-two Y 55)
        V.space ker₂ Span.A (compGroupHom (coHomHom∙ 55 f) test) live
        (λ v → cong (fst test) (K₀.L.kernel v) ∙ pres1 (snd test))
        using (detected; exhaust; include; span)
      abstract
        left : has S.span Span.B
        left = S.include (SqRed⁺ 53 1 τ) Span.B
          (K₀.reads _ _ (N.square 53 1 τ top first)) (V.include _ Q.generator)
        right : has S.span R
        right = S.include ι R (K₀.reads _ _ second) V.generator

    abstract
      first-cover : (v : fst (H W 53)) → has P.space v
      first-cover v = T.rec (prop P.space v) (λ
        { (inl e) → ker₁ v e
        ; (inr e) → image P.space J.L.δ (At.red-two W 53) ker₁ τ v
            (J.reads τ top first ∙ sym e) P.generator })
        (high (fst J.L.δ v) (J.L.kernel v))

      second-cover : (v : fst (H W 54)) → has V.space v
      second-cover = S.exhaust (Span.On.all S.span S.detected left right)
