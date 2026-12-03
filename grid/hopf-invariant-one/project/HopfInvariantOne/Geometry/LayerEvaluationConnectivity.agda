{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LayerEvaluationConnectivity where

-- The synthetic range argument at loop level for the actual layer
-- evaluation cofib(fiber(q)→X)→P.  The Blakers--Massey representative is
-- explicitly compared with the evaluation-compatible representative.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙)
open import Cubical.HITs.Pushout.Base using (push; inr)
open import Cubical.HITs.Truncation.Base using (∥_∥_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
import HopfInvariantOne.Geometry.FiberSequence as FS
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as FE
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
open import HopfInvariantOne.Geometry.DeloopConnectivity
import HopfInvariantOne.Geometry.ConnectedCohomology as CH

private
  variable
    ℓ : Level

module Evaluation {X P : Pointed ℓ} (q : X →∙ P) where
  module F = FS.FiberSequence q
  module E = FE.Evaluation q
  module C = CG.Cogap F.inclusion

  relative-representative-comparison : C.relative-loop ≡ E.relative-loop
  relative-representative-comparison = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ { (a , p) →
      cong (λ h → push a ∙ (cong inr p ∙ h))
        (sym (lUnit (sym (push (pt (fiber∙ q))))))
      ∙ assoc (push a) (cong inr p) (sym (push (pt (fiber∙ q)))) })

  evaluation-square : Ω→ E.evaluation ∘∙ C.relative-loop
    ≡ ≃∙map F.canonical-fiber-equivalence
  evaluation-square = cong (Ω→ E.evaluation ∘∙_) relative-representative-comparison
    ∙ E.evaluation-square

  composite-is-equivalence : isEquiv ((Ω→ E.evaluation ∘∙ C.relative-loop) .fst)
  composite-is-equivalence = subst isEquiv (sym (cong fst evaluation-square))
    (F.canonical-fiber-equivalence .fst .snd)

  module Range (n m : ℕ)
    (connected-fiber : isConnected (suc n) (typ (fiber∙ q)))
    (connected-inclusion : isConnectedFun (suc m) (F.inclusion .fst)) where

    module B = C.Connectivity n m connected-fiber connected-inclusion

    -- Since the composite is an equivalence, the pinned cancellation
    -- theorem raises the connectivity of the looped evaluation by one.
    -- This statement records the exact library hlevel, not a translated
    -- informal integer-connectivity convention.
    loop-evaluation-connected : isConnectedFun (suc (n + m)) (Ω→ E.evaluation .fst)
    loop-evaluation-connected = isConnectedFunCancel
      (C.relative-loop .fst) (Ω→ E.evaluation .fst) (n + m)
      B.relative-loop-connected
      (isEquiv→isConnected _ composite-is-equivalence (suc (n + m)))

    loop-evaluation-truncation-iso : Iso
      (∥ typ (Ω E.layer) ∥ (suc (n + m)))
      (∥ typ (Ω P) ∥ (suc (n + m)))
    loop-evaluation-truncation-iso = connectedTruncIso
      (suc (n + m)) (Ω→ E.evaluation .fst) loop-evaluation-connected

    private
      inclusion-connected-one : isConnectedFun 1 (F.inclusion .fst)
      inclusion-connected-one = isConnectedFunSubtr 1 m (F.inclusion .fst)
        (subst (λ k → isConnectedFun k (F.inclusion .fst)) (+-comm 1 m) connected-inclusion)

      layer-connected : isConnected 2 (typ E.layer)
      layer-connected = isConnectedCofib zero inclusion-connected-one

    evaluation-connected : isConnected 3 (typ P)
      → isConnectedFun (2 + (n + m)) (E.evaluation .fst)
    evaluation-connected connected-target = deloop-connected-map (suc (n + m)) E.evaluation
      layer-connected connected-target loop-evaluation-connected

    evaluation-truncation-iso : isConnected 3 (typ P) → Iso
      (∥ typ E.layer ∥ (2 + (n + m))) (∥ typ P ∥ (2 + (n + m)))
    evaluation-truncation-iso connected-target = connectedTruncIso
      (2 + (n + m)) (E.evaluation .fst) (evaluation-connected connected-target)

    -- In every d≤n+m, this is an equivalence of actual reduced cohomology
    -- AbGroups whose function is exactly pullback by the actual layer map.
    cohomology-equivalence : (G : AbGroup ℓ) (d : ℕ) → d ≤ n + m
      → isConnected 3 (typ P)
      → AbGroupEquiv (coHomRedGr d G P) (coHomRedGr d G E.layer)
    cohomology-equivalence G d bound connected-target = CH.Pullback.cohomology-equivalence G d
      E.evaluation (isConnectedFun≤ (2 + d) (2 + (n + m)) (E.evaluation .fst)
        (suc-≤-suc (suc-≤-suc bound)) (evaluation-connected connected-target))

    cohomology-equivalence-is-pullback : (G : AbGroup ℓ) (d : ℕ) (bound : d ≤ n + m)
      (connected-target : isConnected 3 (typ P))
      → cohomology-equivalence G d bound connected-target .fst .fst
        ≡ coHomFun∙ {G = G} d E.evaluation
    cohomology-equivalence-is-pullback G d bound connected-target = refl
