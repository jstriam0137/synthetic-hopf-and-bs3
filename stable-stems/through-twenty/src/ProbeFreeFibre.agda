{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeFibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ConnectedCohomology using (module Pullback)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂; squash₂)
open IsGroupHom

-- The first equation is in degree 55. The next ones start in
-- degree 61, so every target contribution here factors through
-- the projection onto the first equation.
open import ProbeFreeDomain using (B; cB; iz; iv)
open import ProbeLowWords using (u51; u53; u55; cases₁; avoid)
open import ProbeLowWordsFour using (clear-v)
import SingleEMBasis
import StableFiberPullback
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)

module Over (D : Pointed₀) (c : isConnected 61 (typ D))
  (f : B →∙ Product∙ (K 55) D) where
  Y = Product∙ (K 55) D
  pr : Y →∙ K 55
  pr = fst , refl
  q = pr ∘∙ f

  private
    abstract
      cy : isConnected 56 (typ Y)
      cy = connected-sigma {A = typ (K 55)} {B = λ _ → typ D} 56
        (isConnectedEM 55) (λ _ → isConnectedSubtr 56 5 c)
      cp : isConnectedFun 61 (fst pr)
      cp y = isConnectedRetractFromIso 61 (invIso (fiberProjIso _ (λ _ → typ D) y)) c

  F = fiber∙ f
  p : F →∙ B
  p = fst , refl
  private
    abstract
      ct : isConnected 53 (typ Y)
      ct = isConnectedSubtr 53 3 cy
  abstract
    connected : isConnected 52 (typ F)
    connected = StableFiberPullback.At.connected 50 f cB ct ℤ/2

  private
    module Layer (n : ℕ) (b : 2 + n ≤ 61) where
      module P = Pullback ℤ/2 n pr (isConnectedFun≤ (2 + n) 61 (fst pr) b cp)
        using (cohomology-equivalence)
      iso = fst P.cohomology-equivalence
      pull = fst iso
      read = invEq iso
      abstract
        factor : (u : fst (H Y n)) → coHomFun∙ n f u ≡ coHomFun∙ n q (read u)
        factor u = cong (coHomFun∙ n f) (sym (secEq iso u)) ∙ Functor.compose ℤ/2 n f pr (read u)
        check : (u : fst (H Y n)) → read u ≡ 0ₕ∙ n → u ≡ 0ₕ∙ n
        check u z = sym (secEq iso u) ∙ cong pull z ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} n pr))
    module T₅₆ = Layer 56 (3 , refl) using (check; factor; read)
    module T₅₈ = Layer 58 (1 , refl) using (factor; read)

  abstract
    vacant : (x : fst (H F 46)) → x ≡ 0ₕ∙ 46
    vacant x = isContr→isProp (SingleEMBasis.below F 46 (isConnectedSubtr 48 4 connected)) x _

    lift₁ : isSurjective (coHomHom∙ {G = ℤ/2} 53 p)
    lift₁ = StableFiberPullback.At.Range.low 50 f cB ct ℤ/2 53 (48 , refl) (isContr→isProp (SingleEMBasis.below Y 54 cy))

  module Given (on-z : ∣ q ∘∙ iz ∣₂ ≡ SqRed⁺ 53 2 u53)
      (on-v : ∣ q ∘∙ iv ∣₂ ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u51)) where
    private
      abstract
        first : coHomFun∙ 56 iz (coHomFun∙ 56 q (SqRed⁺ 55 1 u55)) ≡ SqRed⁺ 55 1 (SqRed⁺ 53 2 u53)
        first = Functor.compose ℤ/2 56 iz q (SqRed⁺ 55 1 u55)
          ∙ SqRed⁺-natural 55 1 (q ∘∙ iz) u55
          ∙ cong (SqRed⁺ 55 1) (cong ∣_∣₂ (∘∙-idʳ (q ∘∙ iz)) ∙ on-z)

        clears : (x : fst (H Y 56)) (a : fst (H (K 53) 53)) →
          coHomFun∙ 56 iz (coHomFun∙ 56 f x) ≡ SqRed⁺ 54 2 (SqRed⁺ 53 1 a) → x ≡ 0ₕ∙ 56
        clears x a e = T.rec (squash₂ _ _) (λ where
          (inl z) → T₅₆.check x z
          (inr a₁) → Empty.rec (avoid a (sym e ∙ cong (coHomFun∙ 56 iz)
            (T₅₆.factor x ∙ cong (coHomFun∙ 56 q) a₁) ∙ first))) (cases₁ (T₅₆.read x))

        mono : isInjective (coHomHom∙ {G = ℤ/2} 56 f)
        mono x z = clears x (0ₕ∙ 53) (cong (coHomFun∙ 56 iz) z ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 56 iz))
          ∙ sym (pres1 (snd (compGroupHom (SqRed⁺Hom {A = K 53} 53 1) (SqRed⁺Hom {A = K 53} 54 2)))))

    abstract
      lift₂ : isSurjective (coHomHom∙ {G = ℤ/2} 55 p)
      lift₂ = StableFiberPullback.At.Range.onto 50 f cB ct ℤ/2 55 (46 , refl) mono

      exclude₁ : (x : fst (H B 56)) (a : fst (H (K 53) 53)) →
        coHomFun∙ 56 iz x ≡ SqRed⁺ 54 2 (SqRed⁺ 53 1 a) →
        coHomFun∙ 56 p x ≡ 0ₕ∙ 56 → x ≡ 0ₕ∙ 56
      exclude₁ x a e h = T.rec (squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (coHomFun∙ 56 f) (clears v a (cong (coHomFun∙ 56 iz) t ∙ e))
        ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 56 f)) }) (StableFiberPullback.At.Range.from-target 50 f cB ct ℤ/2 56 (45 , refl) x h)

      exclude₂ : (x : fst (H B 58)) → coHomFun∙ 58 p x ≡ 0ₕ∙ 58 → coHomFun∙ 58 iv x ≡ 0ₕ∙ 58
      exclude₂ x e = T.rec (squash₂ _ _) (λ { (v , t) →
        cong (coHomFun∙ 58 iv) (sym t ∙ T₅₈.factor v) ∙ Functor.compose ℤ/2 58 iv q (T₅₈.read v)
          ∙ clear-v (q ∘∙ iv) on-v (T₅₈.read v) }) (StableFiberPullback.At.Range.from-target 50 f cB ct ℤ/2 58 (43 , refl) x e)
