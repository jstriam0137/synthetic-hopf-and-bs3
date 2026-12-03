{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderIteratedCone where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘∙; Ω^_; Ω^→; Ω^→∘∙; Ω≃∙; isEquivΩ→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.EMModTwoRigidity as Rigidity
import HopfInvariantOne.Geometry.IteratedConeRelativeScore as Score
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedLoopEMEvaluation as Loop
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.RelativeCofiberFiberClass as F
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Geometry.SuspensionEvaluation as S
import HopfInvariantOne.Continuation.ReaderPinnedIteration as Pin
import HopfInvariantOne.Continuation.ReaderIteratedTransposition as Sign

private
  K = EM∙ ℤ/2
  unique : {X : Pointed₀} (d : ℕ) (e f : X ≃∙ K d) → ≃∙map e ≡ ≃∙map f
  unique d e f = sym (∘∙-idʳ a)
    ∙ cong (_∘∙ a) (sym (Rigidity.EM-mod2-self-equivalence-identity d (compEquiv∙ (invEquiv∙ e) f)))
    ∙ ∘∙-assoc b (≃∙map (invEquiv∙ e)) a ∙ cong (b ∘∙_) (≃∙→ret/sec∙ e .fst) ∙ ∘∙-idˡ b
    where
    a = ≃∙map e
    b = ≃∙map f
  loop-preserves : {A B : Pointed₀} (r : ℕ) (f : A →∙ B) → isEquiv (f .fst) → isEquiv (Ω^→ r f .fst)
  loop-preserves zero f p = p
  loop-preserves (suc r) f p = isEquivΩ→ (Ω^→ r f) (loop-preserves r f p)
  loops : {A B : Pointed₀} (r : ℕ) (e : A ≃∙ B) → (Ω^ r) A ≃∙ (Ω^ r) B
  loops r e = (Ω^→ r f .fst , loop-preserves r f (e .fst .snd)) , Ω^→ r f .snd
    where f = ≃∙map e

module At {A B P : Pointed₀} (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P)
  (r n : ℕ) (low : L.loopObject r P ≃∙ K (3 + n)) (high : P ≃∙ K (3 + (r + n))) where
  private
    m = r + n
    g = L.loopArrow r f
    up = L.iterated-extension 0 f q h
    down = L.iterated-extension r f q h
    s = Score.At.score f q h 0
    module T = Pin.At r f s
    b = ≃∙map (Fiber.fiber-loop-equivalence r f)
    k = S.inverse-loop (2 + n)
    k' = S.inverse-loop (2 + m)
    lower = ≃∙map low ∘∙ down
    upper = ≃∙map high ∘∙ up
    left = compEquiv∙ (Ω≃∙ low) k
    right = compEquiv∙ (Ω≃∙ high) k'
    e = Loop.At.coefficient r n
    a = compEquiv∙ (compEquiv∙ (Pin.reorder r P) T.coefficient-equiv) left
    c = compEquiv∙ (loops r right) e
    p = ua∙ (high .fst) (high .snd) ∙ cong (λ j → K (2 + j)) (sym (+-suc r n))
    raw : F.At.obs g n lower ≡ ≃∙map left ∘∙ Score.At.score f q h r
    raw = cong (≃∙map k ∘∙_) (cong (_∘∙ CG.Cogap.relative-loop g) (Ω→∘∙ (≃∙map low) down)
            ∙ ∘∙-assoc (Ω→ (≃∙map low)) (Ω→ down) (CG.Cogap.relative-loop g))
      ∙ sym (∘∙-assoc (≃∙map k) (Ω→ (≃∙map low)) (Score.At.score f q h r))
    base : F.At.obs f m upper ≡ ≃∙map right ∘∙ s
    base = cong (≃∙map k' ∘∙_) (cong (_∘∙ CG.Cogap.relative-loop f) (Ω→∘∙ (≃∙map high) up)
            ∙ ∘∙-assoc (Ω→ (≃∙map high)) (Ω→ up) (CG.Cogap.relative-loop f))
      ∙ sym (∘∙-assoc (≃∙map k') (Ω→ (≃∙map high)) s)
    high-reads : Ω^→ r (F.At.obs f m upper) ≡ Ω^→ r (≃∙map right) ∘∙ Ω^→ r s
    high-reads = cong (Ω^→ r) base ∙ Ω^→∘∙ r (≃∙map right) s

  abstract
    observes : F.At.obs (Ω^→ r f) n (lower ∘∙ M.Target.back f r) ≡
      Loop.At.On.representative r n (fiber∙ f) (F.At.obs f m upper) ∘∙ b
    observes = →∙Homogeneous≡ (isHomogeneousEM (2 + n)) (funExt λ x →
      cong (λ w → w .fst x) (T.observation n lower)
      ∙ cong (λ w → w .fst (T.fiber-back .fst x)) raw
      ∙ cong (λ w → ≃∙map left .fst (w .fst (T.fiber-back .fst x))) (Sign.computes-at r (suc n) p f q h)
      ∙ cong (λ w → ≃∙map left .fst (w .fst x)) T.read
      ∙ cong (λ w → w .fst (Ω^→ r s .fst (b .fst x))) (unique (2 + n) a c)
      ∙ cong (λ w → ≃∙map e .fst (w .fst (b .fst x))) (sym high-reads))
