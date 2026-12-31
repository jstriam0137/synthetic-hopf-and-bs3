{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopFamilyReadout where

-- The loop family on the second Adams layer. Its inclusion into the
-- third stage reads the prescribed values, independently of any choice
-- of representatives of the third-stage observations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import AdamsTerms using (H)
open import SteenrodChains using (shift; count; all; good)
open import SteenrodBasisCoverage using (True)
open import StableProfiles using (P2; P3; R3)
open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
import LoopIncidenceRows

Index = Fin (count P2)
d : ℕ → ℕ
d i = 43 + shift P2 i

L : Pointed₀
L = ((i : Index) → typ (K (suc (d (fst i))))) , (λ i → pt (K (suc (d (fst i)))))

proj : (i : Index) → L →∙ K (suc (d (fst i)))
proj i = (λ x → x i) , refl

module At (U : Pointed₀) (entry : (i : ℕ) → U →∙ K (d i)) where
  v : Susp∙ (typ U) →∙ L
  fst v x i = fst (cup-suspend (d (fst i)) (entry (fst i))) x
  snd v = funExt (λ i → snd (cup-suspend (d (fst i)) (entry (fst i))))

  module On {X : Pointed₀} (q : X →∙ L)
    (fundamental : (i : ℕ) → fst (H L (suc (d i))))
    (coordinate : (i : Index) → fundamental (fst i) ≡ ∣ proj i ∣₂) where
    module C = LoopIncidenceRows.Along {U = U} q v P2 42 fundamental (λ i → ∣ entry i ∣₂)
    open C public using (j)

    abstract
      correct : C.RowsAgree
      correct i p =
        cong (coHomFun∙ (suc (d i)) v) (coordinate (i , <→<ᵗ p))
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc (d i))) refl)
        ∙ cup-suspension-standard (d i) ∣ entry i ∣₂

    private
      e : ℕ → ℕ
      e i = 43 + shift P3 i

      graded : (i : Fin 9) → True (all (good P2 (shift P3 (fst i))) (R3 (fst i)))
      graded (0 , tt) = tt
      graded (1 , tt) = tt
      graded (2 , tt) = tt
      graded (3 , tt) = tt
      graded (4 , tt) = tt
      graded (5 , tt) = tt
      graded (6 , tt) = tt
      graded (7 , tt) = tt
      graded (8 , tt) = tt

    abstract
      reads : (i : Fin 9) (z : fst (H (fiber∙ q) (e (fst i)))) →
        coHomFun∙ (suc (e (fst i))) C.E.evaluation (C.B.expression (shift P3 (fst i)) (R3 (fst i)))
          ≡ fst (C.D.connecting (e (fst i))) z →
        coHomFun∙ (e (fst i)) j z ≡ C.C.expression (shift P3 (fst i)) (R3 (fst i))
      reads i z eq = C.Given.reads correct (shift P3 (fst i)) z (R3 (fst i)) (graded i) eq
