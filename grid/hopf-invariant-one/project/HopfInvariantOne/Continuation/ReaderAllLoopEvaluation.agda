{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderAllLoopEvaluation where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as EM
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedCounitEMNormalization as Coeff
import HopfInvariantOne.Geometry.IteratedLoopEMEvaluation as Loop
import HopfInvariantOne.Geometry.IteratedSuspendedEvaluation as Grade
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.LoopedCofiberRelativePairing as R
import HopfInvariantOne.Geometry.LoopedCofiberSuspendedPairing as Susp
import HopfInvariantOne.Geometry.RelativeCofiberFiberClass as F
import HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare as Shift
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Continuation.ReaderIteratedCone as Read

private
  K = EM∙ ℤ/2
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  change : {d k : ℕ} (p : d ≡ k) → K d ≃∙ K k
  change {d} = J (λ k _ → K d ≃∙ K k) (idEquiv∙ _)
  change-class : {d k : ℕ} {X : Pointed₀} (p : d ≡ k) (v : X →∙ K d) →
    subst (H X) p ST.∣ v ∣₂ ≡ ST.∣ ≃∙map (change p) ∘∙ v ∣₂
  change-class {d} {X = X} = J (λ j p → (v : X →∙ K d) →
    subst (H X) p ST.∣ v ∣₂ ≡ ST.∣ ≃∙map (change p) ∘∙ v ∣₂)
    (λ v → transportRefl ST.∣ v ∣₂ ∙ cong ST.∣_∣₂
      (sym (∘∙-idʳ v) ∙ cong (λ e → ≃∙map e ∘∙ v) (sym (transportRefl (idEquiv∙ _)))))

module At {A B : Pointed₀} (f : A →∙ B) (r n : ℕ) where
  private
    d = 3 + n
    m = r + n
    X = C.PointedArrow.Cofiber f
    Y = C.PointedArrow.Cofiber (L.loopArrow r f)
    P = K (r + d)
    c = Grade.degree r (suc n)
    e = +-suc r n
    c' = cong (2 +_) e
    high = compEquiv∙ (change c) (change c')
    low : L.loopObject r P ≃∙ K d
    low = (Coeff.coefficient r d .fst , Coeff.coefficient-is-equiv r d) , Coeff.coefficient r d .snd
    b = ≃∙map (Fiber.fiber-loop-equivalence r f)
    module T = Loop.At.On r n (fiber∙ f)
    module E = EM.Evaluation ℤ/2 n
    module Z = AbGroupStr (ℤ/2 .snd)

  original : H X (r + d) → H X (3 + m)
  original u = subst (λ j → H X (2 + j)) e (subst (H X) c u)
  private
    Pairing : H X (r + d) → Type₀
    Pairing u = (x : πAb n (fiber∙ (Ω^→ r f)) .fst) →
      D.relative-evaluation n (Ω^→ r f) (R.Target.shifted f r d u) .fst x
      ≡ D.relative-evaluation m f (original u) .fst (Shift.At.relative r n f .fst .fst x)

    module Representative (v : X →∙ P) where
      iso = Cone.pointedConeMappingIso f P
      cone = Iso.inv iso v
      q = cone .fst
      h = cone .snd
      up = L.iterated-extension 0 f q h
      down = L.iterated-extension r f q h
      lower = (≃∙map low ∘∙ down) ∘∙ M.Target.back f r
      upper = ≃∙map high ∘∙ up
      base : up ≡ v
      base = Iso.sec iso v
      shifted : R.Target.shifted f r d ST.∣ v ∣₂ ≡ ST.∣ lower ∣₂
      shifted = cong (coHomFun∙ d (M.Target.back f r))
        (cong (λ w → M.desuspend r d Y .fst ST.∣ w ∣₂)
          (cong (_∘∙ L.omega r f) (sym base) ∙ L.evaluation r f q h)
         ∙ Coeff.on-representative r d down)
      raised : original ST.∣ v ∣₂ ≡ ST.∣ upper ∣₂
      raised = cong (subst (λ j → H X (2 + j)) e) (change-class c v)
        ∙ change-class c' (≃∙map (change c) ∘∙ v)
        ∙ cong ST.∣_∣₂ (sym (∘∙-assoc (≃∙map (change c')) (≃∙map (change c)) v)
                         ∙ cong (≃∙map high ∘∙_) (sym base))
      point : Pairing ST.∣ v ∣₂
      point x = cong (λ z → D.relative-evaluation n (Ω^→ r f) z .fst x) shifted
        ∙ F.At.evaluates (Ω^→ r f) n ST.∣ lower ∣₂ x
        ∙ cong (λ z → E.evaluate z .fst x) (cong ST.∣_∣₂ (Read.At.observes f q h r n low high))
        ∙ cong (λ z → z .fst x) (E.evaluate-natural b (T.lower (F.At.pull f m ST.∣ upper ∣₂)))
        ∙ sym (T.evaluates (F.At.pull f m ST.∣ upper ∣₂) (πAbMap n b .fst x))
        ∙ sym (F.At.evaluates f m ST.∣ upper ∣₂ (Shift.At.relative r n f .fst .fst x))
        ∙ cong (λ z → D.relative-evaluation m f z .fst (Shift.At.relative r n f .fst .fst x)) (sym raised)

  abstract
    evaluation : (u : H X (r + d)) → Pairing u
    evaluation = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Z.is-set _ _)) Representative.point

module Square {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r q ∘∙ a ≡ b ∘∙ p) (n : ℕ) where
  private
    module Z = Susp.At p q r a b e n
    module M' = M.Square p q r a b e
    module R' = R.Square p q r a b e

  abstract
    pairing : (x : πAb n (fiber∙ p) .fst) (u : H (C.PointedArrow.Cofiber q) (r + (3 + n))) →
      D.relative-evaluation n p (M'.pull (3 + n) .fst u) .fst x
      ≡ D.relative-evaluation (r + n) q (Z.original u) .fst (Z.induced-relative x)
    pairing x u = R'.pairing n x u ∙ At.evaluation q r n u _
