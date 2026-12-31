{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreBinaryBoundary where

-- Elementary operations on mod-two transgressions in the cofiber
-- presentation. These statements require no connectivity hypothesis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import AdamsTerms using (H; module At)
import Cubical.Algebra.AbGroup.Base
import ProbeDecoder
import FibreBoundaryNaturality
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

scale : (X : Pointed₀) (n : ℕ) → fst (H X n) → Bool → fst (H X n)
scale X n = ProbeDecoder.At.scale (H X n) (At.red-two X n)

module On {D Y : Pointed₀} (f : D →∙ Y) where
  module N = FibreBoundaryNaturality.Over f
  open N using (Boundary; module E; module C)
  W = fiber∙ f
  module AtDegree (n : ℕ) where
    private
      pull = coHomHom∙ {G = ℤ/2} (suc n) E.evaluation
      δ = C.connecting n
      module F = Exact.Functor ℤ/2 n using (compose)
    abstract
      zero : Boundary n (0ₕ∙ n) (0ₕ∙ (suc n))
      zero = pres1 (snd pull) ∙ sym (pres1 (snd δ))

      ground : {X : Pointed₀} (p : D →∙ X) (x : fst (H X n)) →
        Boundary n (coHomFun∙ n (p ∘∙ E.fiber-inclusion) x) (0ₕ∙ (suc n))
      ground p x = pres1 (snd pull) ∙ sym (C.connecting-restriction-zero n (coHomFun∙ n p x))
        ∙ cong (fst δ) (F.compose E.fiber-inclusion p x)

      plus : {x y : fst (H W n)} {a b : fst (H Y (suc n))} →
        Boundary n x a → Boundary n y b → Boundary n (x +ₕ∙ y) (a +ₕ∙ b)
      plus {x} {y} {a} {b} p q = pres· (snd pull) a b ∙ cong₂ _+ₕ∙_ p q ∙ sym (pres· (snd δ) x y)

      by : {x : fst (H W n)} {a : fst (H Y (suc n))} → Boundary n x a →
        (i : Bool) → Boundary n (scale W n x i) (scale Y (suc n) a i)
      by p false = zero
      by p true = p

      extra : {X : Pointed₀} (p : D →∙ X) (x : fst (H X n))
        (w : fst (H W n)) (a : fst (H Y (suc n))) → Boundary n w a →
        Boundary n (coHomFun∙ n (p ∘∙ E.fiber-inclusion) x +ₕ∙ w) a
      extra p x w a e = cong (fst pull) (sym (Cubical.Algebra.AbGroup.Base.AbGroupStr.+IdL (snd (H Y (suc n))) a))
        ∙ plus (ground p x) e
