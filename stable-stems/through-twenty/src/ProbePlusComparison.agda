{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbePlusComparison where

-- The integral Bockstein of Q raises the comparison by a single
-- high equation. Its inclusion preserves the degrees needed to
-- choose the transgressions in the comparison fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import AdamsTerms using (H)
open import TowerProbe using (G)
open import TowerProbeComparison using (module I)
open import TowerProbeEquations using (Integral)
open import ProbeComparisonProduct using (_∧c_; below; module Along)
import ProbeComparisonRange as R
import ProbePlus
import TowerProbeEquations
import TowerProbeComparison
import StableFiberPullback

pull : {X Y : Pointed₀} (d : ℕ) → X →∙ Y → AbGroupHom (H Y d) (H X d)
pull = coHomHom∙ {G = ℤ/2}

module On (v : Integral) where
  private module U₀ = TowerProbeEquations.From (fst v) using (U; f; to-G)
  open ProbePlus.On (fst v) (snd v) using (βQ; U⁺; d; project)
  private
    module A = StableFiberPullback.At 40 βQ (R.On.base (fst v))
      (isConnectedSubtr 43 22 (isConnectedKn 63)) ℤ/2 using (module Range)
    module M = TowerProbeComparison.From U⁺ project using (D; to-X)
    module N = TowerProbeComparison.From U₀.U U₀.to-G using (to-X)
    abstract
      small : (n k : ℕ) → k + (2 + n) ≡ 65 → isProp (fst (H ProbePlus.Out.Z n))
      small n k h x y = let q = below ProbePlus.Out.Z n
                              (isConnectedSubtr (2 + n) k
                                (subst (λ j → isConnected j (typ ProbePlus.Out.Z)) (sym h)
                                  (isConnectedKn 63))) in q x ∙ sym (q y)

  abstract
    connected : isConnected 46 (typ U⁺)
    connected = R.fibre βQ (R.fibre U₀.f R.stage R.right) (isConnectedSubtr 47 18 (isConnectedKn 63))

    base : isConnected 42 (typ U⁺)
    base = isConnectedSubtr 42 4 connected

    middle : isConnected 46 (typ M.D)
    middle = connected ∧c isConnectedSubtr 46 2 (isConnectedKn 46)

  module At (n k : ℕ) (bound : k + (2 + n) ≡ 62) (b : 1 + n ≤ 82) where
    private
      module L = A.Range n b using (low; mono)
      module F = Functor ℤ/2 n using (compose)
    abstract
      mono : isInjective (pull n d)
      mono = L.mono (small n (3 + k) (cong (3 +_) bound))

      ker : (z : fst (H G n)) → coHomFun∙ n project z ≡ 0ₕ∙ n → coHomFun∙ n U₀.to-G z ≡ 0ₕ∙ n
      ker z t = mono _ (F.compose d U₀.to-G z ∙ t)

      inject : isInjective (pull n U₀.to-G) → isInjective (pull n project)
      inject e z t = e z (ker z t)

      onto : isSurjective (pull n d)
      onto = L.low (small (1 + n) (2 + k) (cong (2 +_) ((+-suc k (2 + n)) ∙ cong (1 +_) bound)))
        where open import Cubical.Data.Nat using (+-suc)

      cover : isSurjective (pull n U₀.to-G) → isSurjective (pull n project)
      cover l x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (z , s) →
        z , sym (F.compose d U₀.to-G z) ∙ cong (coHomFun∙ n d) s ∙ t }) (l v) }) (onto x)

  private module P = Along 60 (20 , refl) {U⁺} {U₀.U} {I.Z} base (R.On.base (fst v)) R.integral d
  abstract
    reflect : (z : fst (H TowerProbeComparison.X 60)) → coHomFun∙ 60 M.to-X z ≡ 0ₕ∙ 60 →
      coHomFun∙ 60 N.to-X z ≡ 0ₕ∙ 60
    reflect z p = P.mono (At.mono 60 0 refl (21 , refl)) _ (Functor.compose ℤ/2 60 P.map N.to-X z
      ∙ Functor.homotopy ℤ/2 60 _ M.to-X (λ _ → refl) z ∙ p)
