{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SphereMoore where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import StemSeven.KernelGoal as Kernel
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondStage as Second
import StemSeven.HighThirdStage as Third
import StemSeven.ExtraRelations as R

private
  module RelationLifts where
    -- The degree-29 kernel has six low columns and one exceptional column.
    -- Lifts of the low columns vanish on both test spaces. Thus, modulo
    -- classes vanishing on both spaces, a lift is either 0 or a lift of R₁₀.
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Sum.Base using (inl)
    open import Cubical.Data.Fin.Base using (fzero; fsuc)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomHom∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; module Connecting)
    import StemSeven.ExtraCycles as Cycles
    import StemSeven.HighObservationExpressions as W
    import StemSeven.Invisible as Test

    module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
      (span : Third.At.Span28 r s) (covers : Kernel.At.Goal r) where
      module L = Cycles.At r using (value; lift8; lift10; module L)
      module F = First.Stage.R.Chosen r using (module S; module C)
      module K = Kernel.At r using (module A; module D)
      module V = Test.At F.S.next
      private
        open IsGroupHom
        module E = LES.Sequence F.S.projection ℤ/2 28 using (connecting;
          quotient-connecting-zero; connecting-injective-if-quotient-surjective)
        module J = LES.Sequence First.I.S.projection ℤ/2 29 using (connecting)
        δ = E.connecting
        H = coHomRed 29 ℤ/2 F.C.Cofiber
        Low : (d : ℕ) → coHomRed (suc d) ℤ/2 F.C.Cofiber → Type₀
        Low d z = Σ[ t ∈ coHomRed d ℤ/2 F.S.next ]
          (L.L.connecting d .fst t ≡ z) × V.Vanish d t

        abstract
          sq : (d i : ℕ) {z : coHomRed (suc d) ℤ/2 F.C.Cofiber} → Low d z →
            Low (d + i) (SqRed⁺ (suc d) i z)
          sq d i (t , p , v) = SqRed⁺ d i t ,
            (sym (Connecting.Sq-connecting F.S.projection d i t) ∙ cong (SqRed⁺ (suc d) i) p) ,
            V.square d i {x = t} v

          low2 : Low 20 (L.value W.r2)
          low2 = ST.∣ s .fst fzero ∣₂ , s .snd fzero , V.low20 ST.∣ s .fst fzero ∣₂
          low4 : Low 22 (L.value W.r4)
          low4 = ST.∣ s .fst (fsuc fzero) ∣₂ , s .snd (fsuc fzero) , V.low22 ST.∣ s .fst (fsuc fzero) ∣₂
          low5 : Low 23 (L.value W.r5)
          low5 = ST.∣ s .fst (fsuc (fsuc fzero)) ∣₂ , s .snd (fsuc
            (fsuc fzero)) , V.low23 ST.∣ s .fst (fsuc (fsuc fzero)) ∣₂
          cycle : (x : fst V.H) → K.D.differential .fst (δ .fst x) ≡ 0ₕ∙ 30
          cycle x = cong (fst J.connecting) (E.quotient-connecting-zero x)
            ∙ pres1 (snd J.connecting)

      module On (e : fst V.H) (e-lift : δ .fst e ≡ L.value R.k0) where
        module U = V.With e
        private
          Raw : H → Type₀
          Raw z = Σ[ t ∈ fst V.H ] (δ .fst t ≡ z) × U.Either t
          P : H → Type₀
          P z = PT.∥ Raw z ∥₁

          zero : P K.A.0g
          zero = PT.∣ V.A.0g , pres1 (snd δ) , inl V.zero ∣₁
          together : {x y : H} → Raw x → Raw y → Raw (x K.A.+ y)
          together (u , a , i) (v , b , j) = u V.A.+ v ,
            (pres· (snd δ) u v ∙ cong₂ K.A._+_ a b) , U.closed {x = u} {y = v} i j
          plus : {x y : H} → P x → P y → P (x K.A.+ y)
          plus {x} {y} = PT.map2 (together {x} {y})
          low : {z : H} → Low 28 z → P z
          low (t , p , v) = PT.∣ t , p , inl v ∣₁

          abstract
            all : (x : fst V.H) → P (δ .fst x)
            all x = covers P (λ _ → PT.squash₁) zero plus
              (low {L.value R.k62} (sq 22 6 {SqRed⁺ 21 2 (L.value W.r2)} (sq 20 2 {L.value W.r2} low2)))
              (low {L.value R.k8} (sq 20 8 {L.value W.r2} low2))
              (low {L.value R.k42} (sq 24 4 {SqRed⁺ 23 2 (L.value W.r4)} (sq 22 2 {L.value W.r4} low4)))
              (low {L.value R.k6} (sq 22 6 {L.value W.r4} low4))
              (low {L.value R.k5} (sq 23 5 {L.value W.r5} low5))
              (PT.rec PT.squash₁ (λ { (t , p) → low {L.value R.k2}
                (sq 26 2 {L.value R.r8} (t , p , V.low26 t)) }) L.lift8)
              PT.∣ e , e-lift , U.special ∣₁ (δ .fst x) (cycle x)

        abstract
          alternatives : (x : fst V.H) → PT.∥ U.Either x ∥₁
          alternatives x = PT.map (λ { (t , p , v) → subst U.Either
            (isInjective→isMono δ (E.connecting-injective-if-quotient-surjective span) {x = t} {y = x} p) v })
            (all x)

-- Pull the class down one stage by exactness. A nonzero exceptional
-- coordinate is detected by the composite with η. Its S²⁸ tester
-- lifts back up because all the observation degrees are smaller.
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty using (rec)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts

import StemSeven.EleventhRestriction as Test
import StemSeven.EtaSigma as Witness
open import StemSeven.Projection using (Projection; SphereFibre)

module At (h : Projection) (q : SphereFibre h)
  (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r)
  (span : Third.At.Span28 r s) (covers : Kernel.At.Goal r) where
  private
    module S = Second.At r using (degree; module Stage)
    module G = S.Stage.R.Chosen s using (observations; module S)
    module L = RelationLifts.At r s span covers
    module F = L.F
    module V = L.V
    module E = LES.Sequence G.S.projection ℤ/2 28 using (kernel-connecting-image-restriction)
    module Y = AbGroupStr (coHomRedGr 28 ℤ/2 (S₊∙ 28) .snd)
    module P = Exact.Functor ℤ/2 28
    second-off : (j : Fin 4) → ¬ (S.degree j ≡ 28)
    second-off (0 , _) = <→≢ (7 , refl)
    second-off (1 , _) = <→≢ (5 , refl)
    second-off (2 , _) = <→≢ (4 , refl)
    second-off (suc (suc (suc _)) , _) = <→≢ (0 , refl)
    module Check (x : coHomRed 28 ℤ/2 G.S.next)
      (spheres : (f : S₊∙ 28 →∙ G.S.next) → coHomFun∙ 28 f x ≡ 0ₕ∙ 28)
      (y : fst V.H) (over : coHomFun∙ 28 G.S.projection y ≡ x) where
      abstract
        below : (f : S₊∙ 28 →∙ F.S.next) → coHomFun∙ 28 f y ≡ 0ₕ∙ 28
        below f = PT.rec (ST.squash₂ _ _) (λ { (g , p) →
          cong (λ k → coHomFun∙ 28 k y) (sym p)
          ∙ sym (P.compose g G.S.projection y) ∙ cong (coHomFun∙ 28 g) over ∙ spheres g })
          (Lifts.At.off G.observations 26 f second-off)

        eliminate : (e : fst V.H) → LES.Sequence.connecting F.S.projection ℤ/2 28 .fst e ≡ L.L.value R.k0 →
          (m : Test.M.Cofiber →∙ F.S.next) → coHomFun∙ 28 m y ≡ 0ₕ∙ 28
        eliminate e p m = PT.rec (ST.squash₂ _ _) apply (L.On.alternatives e p y)
          where
          module U = V.With e
          clash : V.Vanish 28 (y V.A.+ e) →
            (f : S₊∙ 28 →∙ F.S.next) → coHomFun∙ 28 f e ≡ 0ₕ∙ 28
          clash v f = sym (Y.+IdL _) ∙ cong (Y._+ _) (sym (below f))
            ∙ sym (IsGroupHom.pres· (coHomHom∙ {G = ℤ/2} 28 f .snd) y e) ∙ v .fst f
          apply : U.Either y → coHomFun∙ 28 m y ≡ 0ₕ∙ 28
          apply (inl v) = v .snd m
          apply (inr v) = PT.rec (ST.squash₂ _ _) (λ { (f , nz) → rec (nz (clash v f)) })
            (Witness.detects h q r e p)

        finish : (m : Test.M.Cofiber →∙ G.S.next) → coHomFun∙ 28 m x ≡ 0ₕ∙ 28
        finish m = cong (coHomFun∙ 28 m) (sym over) ∙ P.compose m G.S.projection y
          ∙ PT.rec (ST.squash₂ _ _) (λ { (e , p) → eliminate e p (G.S.projection ∘∙ m) }) L.L.lift10

  abstract
    comparison : Test.At.Comparison G.S.projection
    comparison x closed spheres m = PT.rec (ST.squash₂ _ _)
      (λ { (y , p) → Check.finish x spheres y p m }) (E.kernel-connecting-image-restriction x closed)
