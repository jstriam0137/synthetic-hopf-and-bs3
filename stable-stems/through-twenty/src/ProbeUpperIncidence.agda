{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeUpperIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Restrict a realization to the adjoint of the suspended slot.
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import SteenrodChains using (shift)
open import TwentyRelativeDomain using (P; R)
import FreeSteenrodLayer
import LoopIncidenceRows as Rows
import ProbeUpperRows

module E = FreeSteenrodLayer.Layer P 42

module Full (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d : X →∙ K 63) (a₉ : X →∙ K 63) where
  open ProbeUpperRows.Full X a b c d a₉ using (entry; row₀; row₁; row₂; row₃; row₄; row₅)
  S = Susp∙ (typ X)
  v : S →∙ E.L
  fst v x i = fst (cup-suspend (42 + shift P (fst i)) (entry (fst i))) x
  snd v = funExt (λ i → snd (cup-suspend (42 + shift P (fst i)) (entry (fst i))))

  module Along {B : Pointed₀} (q : B →∙ E.L) where
    module A = Rows.Along {U = X} q v P 41 E.fundamental (λ i → ∣ entry i ∣₂)
      using (module D; module E; module Given; RowsAgree; j)
    open A public using (j)

    abstract
      correct : A.RowsAgree
      correct i p = cong (coHomFun∙ (43 + shift P i) v) (E.reads (i , <→<ᵗ p))
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (43 + shift P i)) refl)
        ∙ cup-suspension-standard (42 + shift P i) ∣ entry i ∣₂

    Incident : (u i : ℕ) (b : fst (H (fiber∙ q) (42 + u))) → Type
    Incident u i b = coHomFun∙ (43 + u) A.E.evaluation (E.expression u (R i))
      ≡ fst (A.D.connecting (42 + u)) b

    abstract
      read₀ : (x : fst (H (fiber∙ q) 46)) → Incident 4 0 x →
        coHomFun∙ 46 j x ≡ 0ₕ∙ 46
      read₀ x e = A.Given.reads correct 4 x (R 0) tt e ∙ row₀
      read₁ : (x : fst (H (fiber∙ q) 53)) → Incident 11 1 x →
        coHomFun∙ 53 j x ≡ 0ₕ∙ 53
      read₁ x e = A.Given.reads correct 11 x (R 1) tt e ∙ row₁
      read₂ : (x : fst (H (fiber∙ q) 55)) → Incident 13 2 x →
        coHomFun∙ 55 j x ≡ 0ₕ∙ 55
      read₂ x e = A.Given.reads correct 13 x (R 2) tt e ∙ row₂
      read₃ : (x : fst (H (fiber∙ q) 60)) → Incident 18 3 x →
        coHomFun∙ 60 j x ≡ 0ₕ∙ 60
      read₃ x e = A.Given.reads correct 18 x (R 3) tt e ∙ row₃
      read₄ : (x : fst (H (fiber∙ q) 61)) → Incident 19 4 x →
        coHomFun∙ 61 j x ≡ SqRed⁺ 60 1 ∣ b ∣₂
      read₄ x e = A.Given.reads correct 19 x (R 4) tt e ∙ row₄
      read₅ : (x : fst (H (fiber∙ q) 63)) → Incident 21 5 x →
        coHomFun∙ 63 j x ≡ SqRed⁺ 62 1 ∣ a ∣₂
      read₅ x e = A.Given.reads correct 21 x (R 5) tt e ∙ row₅

module On (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d : X →∙ K 63) =
  Full X a b c d (const∙ _ _)
