{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeFibreBockstein where

-- The extra fibre class in degree 63 has a nonzero Bockstein
-- modulo pullbacks: its boundary is Sq² on K₆₂ and Sq¹ Sq²
-- is nonzero. Closed classes therefore already come from K₅₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import TowerProbeFibres using (V′; f; j; target; module I)
open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import BinarySubspace using (has; base; add; prop)
open import Cubical.Data.Sum.Base using (inr)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Empty as Empty
import BinaryLineKernel
import TowerProbeRange
import FibreBoundaryNaturality
import ProbeEquationReadings

module Q = I.Product (K 62)
private module W = Window 61 2 using (module Basis; all; on-point; u)
private
  module Z = Window 61 3
  module L = TowerProbeRange.Sequence 63 (38 , refl)
  module U = TowerProbeRange.Sequence 64 (37 , refl)
module N = FibreBoundaryNaturality.Over f

private
  module A = At (K 62) using (module R)
  x = SqRed⁺ 62 2 W.u
  module Line = BinaryLineKernel.At (H (K 62) 64) (At.red-two (K 62) 64) x using (detects; line)
  weight : Word → Bool
  weight (3 ∷ []) = true
  weight _ = false

  abstract
    cases : W.Basis.Generate → (y : fst (H (K 62) 64)) → has Line.line y
    cases gen = W.all gen (has Line.line) (prop Line.line) (base Line.line) (add Line.line)
      (T.∣ inr (sym (W.on-point (2 ∷ []) refl) ∙ transportRefl x) ∣₁ , tt)

    active : Z.Basis.Extend → SqRed⁺ 64 1 x ≡ 0ₕ∙ 65 → Empty.⊥
    active ext e = Cubical.Data.Bool.true≢false
      (sym (D.reads 2 (1 ∷ 2 ∷ []) (SqRed⁺ 64 1 x) (A.R.word-agrees 62 (1 ∷ 2 ∷ []) W.u) tt)
        ∙ cong (fst D.χ) e ∙ pres1 (snd D.χ))
      where
      module D = ProbeEquationReadings.Selector 61 3 ext weight

    injective : W.Basis.Generate → Z.Basis.Extend → (y : fst (H target 64)) →
      SqRed⁺ 64 1 y ≡ 0ₕ∙ 65 → y ≡ 0ₕ∙ 64
    injective gen ext y p = Q.Connected.detects c y
      (Line.detects (SqRed⁺Hom 64 1) (active ext) (coHomFun∙ 64 Q.j y) (cases gen _)
        (sym (SqRed⁺-natural 64 1 Q.j y) ∙ cong (coHomFun∙ 65 Q.j) p ∙ pres1 (snd (coHomHom∙ 65 Q.j))))
      where
      c : isConnected 3 (typ (K 62))
      c = isConnectedSubtr 3 60 (isConnectedEM 62)

abstract
  antecedent : W.Basis.Generate → Z.Basis.Extend → (z : fst (H V′ 63)) (y : fst (H (K 51) 64)) →
    SqRed⁺ 63 1 z ≡ coHomFun∙ 64 j y →
    T.∥ Σ[ x ∈ fst (H (K 51) 63) ] coHomFun∙ 63 j x ≡ z ∥₁
  antecedent gen ext z y eq = L.D.kernel-connecting-image-restriction z
    (sym (L.boundary z) ∙ cong L.High.pull (injective gen ext a b) ∙ pres1 (snd L.High.iso))
    where
    a : fst (H target 64)
    a = fst L.δ z
    b : SqRed⁺ 64 1 a ≡ 0ₕ∙ 65
    b = sym (retEq (fst U.High.iso) _)
      ∙ cong (invEq (fst U.High.iso))
        (N.square 63 1 z a (L.boundary z) ∙ cong (fst U.D.connecting) eq
         ∙ U.D.connecting-restriction-zero y)
      ∙ pres1 (snd (Cubical.Algebra.Group.MorphismProperties.invGroupEquiv U.High.iso))
