{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedBarPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-suc; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Read
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FiniteCofiberChartNaturality as Chart
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Milnor
import HopfInvariantOne.Geometry.IteratedSuspendedEvaluation as Grade
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.LoopedCofiberSuspendedPairing as Susp
import HopfInvariantOne.Continuation.ReaderLoopedBarWord as Word
import HopfInvariantOne.Continuation.ReaderAllLoopEvaluation as All

private
  H : Pointed₀ → ℕ → Type₀
  H X t = coHomRed t ℤ/2 X
  Π : Pointed₀ → ℕ → Type₀
  Π X t = πAb t X .fst
  undo : {X : Pointed₀} {d j k : ℕ} (a : d ≡ j) (b : j ≡ k) (c : k ≡ d) (u : H X d) →
    subst (H X) c (subst (H X) b (subst (H X) a u)) ≡ u
  undo {X} a b c u = cong (subst (H X) c) (sym (substComposite (H X) a b u))
    ∙ sym (substComposite (H X) (a ∙ b) c u) ∙ cong (λ z → subst (H X) z u) (isSetℕ _ _ _ refl) ∙ transportRefl u

module Alignment {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (l : ℕ)
  (a : A →∙ (Ω^ l) U) (b : B →∙ (Ω^ l) V) (e : Ω^→ l q ∘∙ a ≡ b ∘∙ p) (n : ℕ) where
  private
    Y = cofib∙ (q .fst)
    m = l + n
    module S = Susp.At p q l a b e n
    module M' = M.Square p q l a b e
    module P = All.Square p q l a b e n
  abstract
    pairing : {j : ℕ} (degree : m ≡ j) (input : 3 + j ≡ l + (3 + n))
      (x : Π (fiber∙ p) n) (u : H Y (3 + j)) →
      D.relative-evaluation n p (M'.pull (3 + n) .fst (subst (H Y) input u)) .fst x ≡
      D.relative-evaluation j q u .fst (subst (Π (fiber∙ q)) degree (S.induced-relative x))
    pairing = J (λ j degree → (input : 3 + j ≡ l + (3 + n)) (x : Π (fiber∙ p) n) (u : H Y (3 + j)) →
      D.relative-evaluation n p (M'.pull (3 + n) .fst (subst (H Y) input u)) .fst x ≡
      D.relative-evaluation j q u .fst (subst (Π (fiber∙ q)) degree (S.induced-relative x)))
      (λ input x u → P.pairing x (subst (H Y) input u)
        ∙ cong (λ v → D.relative-evaluation m q v .fst (S.induced-relative x))
          (undo {X = Y} input (Grade.degree l (suc n)) (cong (2 +_) (+-suc l n)) u)
        ∙ cong (D.relative-evaluation m q u .fst) (sym (transportRefl (S.induced-relative x))))

module Regraded {X Y : Pointed₀} {S T : EMCoordinates} (lo : Observations X S) (hi : Observations Y T) (l : ℕ)
  (a : Stage.next lo →∙ (Ω^ l) (Stage.next hi)) (b : X →∙ (Ω^ l) Y)
  (e : Ω^→ l (Stage.projection hi) ∘∙ a ≡ b ∘∙ Stage.projection lo)
  (range : Milnor.Cutoffs) (s k k' w : ℕ) (shift : l + k ≡ k') (align : l + (2 + k) ≡ 2 + k') (room : w ≤ 2 + k) (room' : w ≤ 2 + k') where
  private
    p = Stage.projection lo
    q = Stage.projection hi
    module P = Word.At p q l a b e range s (2 + k) (2 + k') w
      align room room'
    module V = Ext.At range s (2 + k') w room' (cofib∙ (q .fst))
  module From (v : V.Values) (t : ℕ) (i : t ≤ w) where
    private
      n = k + t
      m = k' + t
      grade = +-assoc l k t ∙ cong (_+ t) shift
      module D' = Chart.Cell lo n
      module H' = Chart.Cell hi m
      module F = Susp.At p q l a b e n
      module L = Read.At.From range s (2 + k) w room D'.F.Q (P.From.values v) t i
      module R = Read.At.From range s (2 + k') w room' H'.F.Q v t i
      module E = V.In v t i
      module B = Bar.In range t
      module Z = Forms.At (B.B s) (B.B (suc s)) ℤ/2
    relative : Π (fiber∙ p) n → Π (fiber∙ q) m
    relative x = subst (Π (fiber∙ q)) grade (F.induced-relative x)
    module Covered (low : D'.F.Coverage) (high : H'.F.Coverage) where
      abstract
        natural : (x : D'.F.π .fst) → L.pull .fst (D'.In.read low x) ≡ R.pull .fst (H'.In.read high (relative x))
        natural x = Z.form-equal (GroupHom≡ (funExt λ z → L.on-word (D'.In.read low x) z
          ∙ cong (D'.In.read low x .fst .fst) (P.From.In.commutes v t i z)
          ∙ D'.In.computes low x _
          ∙ Alignment.pairing p q l a b e n grade (P.degree t) x (E.extension .fst z)
          ∙ sym (H'.In.computes high (relative x) (E.extension .fst z))
          ∙ sym (R.on-word (H'.In.read high (relative x)) z)))

module At {X Y : Pointed₀} {S T : EMCoordinates} (lo : Observations X S) (hi : Observations Y T) (l : ℕ)
  (a : Stage.next lo →∙ (Ω^ l) (Stage.next hi)) (b : X →∙ (Ω^ l) Y)
  (e : Ω^→ l (Stage.projection hi) ∘∙ a ≡ b ∘∙ Stage.projection lo)
  (range : Milnor.Cutoffs) (s k k' w : ℕ) (shift : l + k ≡ k') =
  Regraded lo hi l a b e range s k k' w shift (Grade.degree l k ∙ cong (2 +_) shift)
