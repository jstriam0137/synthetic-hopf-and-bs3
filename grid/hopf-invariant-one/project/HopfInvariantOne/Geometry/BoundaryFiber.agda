{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundaryFiber where

-- The fiber of the actual loop-to-fiber boundary β_f:ΩB→fiber(f) is
-- canonically ΩA.  Its projection to ΩB is the actual loop map Ωf.
-- This supplies exactness for a coherent loop-normalized relative model.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Path using (PathP≃Path; Square→compPath; compPathlEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.FiberSquareNaturality
  using (boundary; projection)

private
  variable
    ℓ : Level

module BoundaryFiber {A B : Pointed ℓ} (f : A →∙ B) where

  private
    Squares : (p : typ (Ω A)) → typ (Ω B) → Type ℓ
    Squares p t = PathP (λ i → f .fst (p i) ≡ pt B) (f .snd ∙ t) (f .snd)

    loop-to-path : (p : typ (Ω A)) → typ (Ω B) ≃ (f .fst (pt A) ≡ pt B)
    loop-to-path p = compEquiv (compPathlEquiv (f .snd))
      (pathToEquiv (λ i → f .fst (p i) ≡ pt B))

    square-fiber-equiv : (p : typ (Ω A))
      → (Σ[ t ∈ typ (Ω B) ] Squares p t)
        ≃ fiber (loop-to-path p .fst) (f .snd)
    square-fiber-equiv p = Σ-cong-equiv-snd
      (λ t → PathP≃Path (λ i → f .fst (p i) ≡ pt B) (f .snd ∙ t) (f .snd))

    squares-contractible : (p : typ (Ω A))
      → isContr (Σ[ t ∈ typ (Ω B) ] Squares p t)
    squares-contractible p = isOfHLevelRespectEquiv 0
      (invEquiv (square-fiber-equiv p))
      (loop-to-path p .snd .equiv-proof (f .snd))

    separate : Iso (typ (fiber∙ (boundary f)))
      (Σ[ p ∈ typ (Ω A) ] Σ[ t ∈ typ (Ω B) ] Squares p t)
    Iso.fun separate (t , path) = cong fst path , t , cong snd path
    Iso.inv separate (p , t , square) = t , ΣPathP (p , square)
    Iso.sec separate _ = refl
    Iso.ret separate _ = refl

  canonical-map : typ (fiber∙ (boundary f)) → typ (Ω A)
  canonical-map (t , path) = cong fst path

  canonical-equivalence : fiber∙ (boundary f) ≃∙ Ω A
  canonical-equivalence .fst = compEquiv (isoToEquiv separate)
    (Σ-contractSnd squares-contractible)
  canonical-equivalence .snd = refl

  projection-point : (z : typ (fiber∙ (boundary f)))
    → Ω→ f .fst (canonical-map z) ≡ z .fst
  projection-point (t , path) =
    doubleCompPath-elim' (sym (f .snd)) (cong (f .fst) (cong fst path)) (f .snd)
    ∙ cong (sym (f .snd) ∙_)
        (Square→compPath (λ i j → path i .snd j) ∙ sym (rUnit (f .snd ∙ t)))
    ∙ assoc (sym (f .snd)) (f .snd) t
    ∙ cong (_∙ t) (lCancel (f .snd))
    ∙ sym (lUnit t)

  projection-square : Ω→ f ∘∙ ≃∙map canonical-equivalence
    ≡ projection (boundary f)
  projection-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt projection-point)

  projection-boundary-null : projection f ∘∙ boundary f
    ≡ const∙ (Ω B) A
  projection-boundary-null = ΣPathP (refl , sym (rUnit refl))
