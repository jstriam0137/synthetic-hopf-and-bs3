{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleLoopComparison where

-- Read a second-stage row on a family of double loops in the first
-- layer. The result is the suspension of the original Steenrod word.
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
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed)
open import AdamsTerms using (H)
open import SteenrodChains using (shift; count; all; good; Chain)
open import SteenrodBasisCoverage using (True)
open import StableProfiles using (P1; P2; R2)
open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
import LoopIncidenceRows
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

private
  module S = LES.Suspension ℤ/2 using (up)
  abstract
    identity : {Y : Pointed₀} (d : ℕ) (u : coHomRed d ℤ/2 Y) →
      coHomFun∙ d (idfun∙ Y) u ≡ u
    identity d = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ a → cong ∣_∣₂ (∘∙-idˡ a))

Index = Fin (count P1)
d : ℕ → ℕ
d i = 43 + shift P1 i

L : Pointed₀
L = ((i : Index) → typ (K (2 + d (fst i)))) , (λ i → pt (K (2 + d (fst i))))

proj : (i : Index) → L →∙ K (2 + d (fst i))
proj i = (λ x → x i) , refl

module From (V : Pointed₀) (χ : (i : ℕ) → V →∙ K (d i)) where
  SV = Susp∙ (typ V)
  u : (i : ℕ) → SV →∙ K (suc (d i))
  u i = cup-suspend (d i) (χ i)

  v : Susp∙ (typ SV) →∙ L
  fst v x i = fst (cup-suspend (suc (d (fst i))) (u (fst i))) x
  snd v = funExt (λ i → snd (cup-suspend (suc (d (fst i))) (u (fst i))))

  module R = LoopIncidenceRows.Along {U = V} (idfun∙ SV) (idfun∙ SV)
    P1 42 (λ i → ∣ u i ∣₂) (λ i → ∣ χ i ∣₂) using (module C; module Given; RowsAgree)

  private
    abstract
      suspended : R.RowsAgree
      suspended i k = identity (suc (d i)) ∣ u i ∣₂
        ∙ cup-suspension-standard (d i) ∣ χ i ∣₂

  module On {X : Pointed₀} (q : X →∙ L)
    (fundamental : (i : ℕ) → fst (H L (2 + d i)))
    (coordinate : (i : Index) → fundamental (fst i) ≡ ∣ proj i ∣₂) where
    module C = LoopIncidenceRows.Along {U = SV} q v P1 43 fundamental (λ i → ∣ u i ∣₂)
    open C public using (j)

    private
      abstract
        correct : C.RowsAgree
        correct i p =
          cong (coHomFun∙ (2 + d i) v) (coordinate (i , <→<ᵗ p))
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (2 + d i)) refl)
          ∙ cup-suspension-standard (suc (d i)) ∣ u i ∣₂

      e : ℕ → ℕ
      e i = 43 + shift P2 i

      graded : (i : Fin 11) → True (all (good P1 (shift P2 (fst i))) (R2 (fst i)))
      graded (0 , tt) = tt
      graded (1 , tt) = tt
      graded (2 , tt) = tt
      graded (3 , tt) = tt
      graded (4 , tt) = tt
      graded (5 , tt) = tt
      graded (6 , tt) = tt
      graded (7 , tt) = tt
      graded (8 , tt) = tt
      graded (9 , tt) = tt
      graded (10 , tt) = tt

    abstract
      reads : (i : Fin 11) (z : fst (H (fiber∙ q) (suc (e (fst i))))) →
        coHomFun∙ (2 + e (fst i)) C.E.evaluation (C.B.expression (shift P2 (fst i)) (R2 (fst i)))
          ≡ fst (C.D.connecting (suc (e (fst i)))) z →
        coHomFun∙ (suc (e (fst i))) j z ≡ fst (S.up (e (fst i)) {A = V})
          (R.C.expression (shift P2 (fst i)) (R2 (fst i)))
      reads i z eq = C.Given.reads correct k z r (graded i) eq
        ∙ sym (identity (suc (e (fst i))) (C.C.expression k r))
        ∙ R.Given.calculate suspended k r (graded i)
        where
        k : ℕ
        k = shift P2 (fst i)
        r : Chain
        r = R2 (fst i)
