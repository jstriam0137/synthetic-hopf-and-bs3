{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.PathFibrationConvergence where

-- Finite convergence for the actual based-path fibration. In positive
-- total degree the page of index r is zero once both bidegrees are at
-- most r. This is derived from explicit source/target vanishing in the
-- actual tower, not supplied as a convergence assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Serre.StableExactCouple using (advance)
open import HopfInvariantOne.Serre.FiniteStableExactCouple using (shift-index)
import HopfInvariantOne.Serre.FiniteStableExactCouple as Finite
import HopfInvariantOne.Serre.MappingStableExactCouple as Initial
import HopfInvariantOne.Serre.MappingPages as Pages
import HopfInvariantOne.Serre.PathFibration as Path
import HopfInvariantOne.Serre.HomotopyVanishing as Vanishing
import HopfInvariantOne.Serre.SectionProjectionRange as Projection

shift-index-suc : (r n : ℕ) → shift-index r (suc n) ≡ suc (shift-index r n)
shift-index-suc zero n = refl
shift-index-suc (suc r) n = shift-index-suc r (suc n)

shift-index-sum : (r n : ℕ) → shift-index r n ≡ r + n
shift-index-sum zero n = refl
shift-index-sum (suc r) n = shift-index-sum r (suc n) ∙ +-suc r n

shift-index-constant : (c r n : ℕ) → shift-index r (c + n) ≡ c + shift-index r n
shift-index-constant zero r n = refl
shift-index-constant (suc c) r n = shift-index-suc r (c + n)
  ∙ cong suc (shift-index-constant c r n)

shift-index-order : (r : ℕ) {n m : ℕ} → n ≤ m → shift-index r n ≤ shift-index r m
shift-index-order zero bound = bound
shift-index-order (suc r) bound = shift-index-order r (suc-≤-suc bound)

connected-monotone : {ℓ : Level} {A : Type ℓ} (n m : ℕ)
  → n ≤ m → isConnected m A → isConnected n A
connected-monotone n m (d , equal) c = isConnectedSubtr n d
  (subst (λ k → isConnected k _) (sym equal) c)

module Construction {ℓB ℓG : Level} (B : Pointed ℓB) (G : AbGroup ℓG) where

  PathFiber : typ B → Type ℓB
  PathFiber b = pt B ≡ b

  module P (N : ℕ) = Path.Construction B G N
  module S = Initial.Construction (typ B) PathFiber G
  module I = Pages.Construction (typ B) PathFiber G
  module F = Finite.Construction S.actual-couple
  open I using (module Page)

  sections-EM-equivalence : (N : ℕ) → P.Tower.Tower.Sections N ≃∙ EM∙ G N
  sections-EM-equivalence N = compEquiv∙ (P.Tower.sections-total-equivalence N)
    (P.total-mapping-equivalence N)

  sections-zero : (N t : ℕ) → 4 + t ≤ N
    → isContr (πAb (suc t) (P.Tower.Tower.Sections N) .fst)
  sections-zero N t bound = isOfHLevelRespectEquiv 0
    (invEquiv (πIso (sections-EM-equivalence N) (suc (suc t)) .fst))
    (Vanishing.connected-homotopy-contractible (EM∙ G N) (3 + t)
      (connected-monotone (5 + t) (suc N) (suc-≤-suc bound) (isConnectedEM N)))

  early-stage-zero : (N q t : ℕ) → q ≤ 3 + t → 4 + t ≤ N
    → isContr (Page.Absolute 0 N q t .fst)
  early-stage-zero N q t bound positive =
    Projection.Construction.Range.stage-from-sections-contractible
      (P.Tower.FiberMapping N) q t bound (sections-zero N t positive)

  late-stage-zero : (N q t : ℕ) → suc N ≤ q
    → isContr (Page.Absolute 0 N q t .fst)
  late-stage-zero N q t bound =
    Vanishing.truncated-homotopy-contractible (P.Stage N q) (3 + t)
      (isContr→isOfHLevel (4 + t) (I.stage-past-terminal N q bound))

  page-zero-shifted : (r N q t : ℕ)
    → q ≤ 3 + shift-index r t
    → 4 + shift-index r t ≤ shift-index r N
    → suc (shift-index r (suc N)) ≤ shift-index r (advance r q)
    → isContr (Page.Layer r N q t .fst)
  page-zero-shifted r N q t left-bound positive right-bound =
    F.layer-from-absolutes-contractible r N q t
      (F.absolute-from-target-contractible r N q t
        (early-stage-zero (shift-index r N) q (shift-index r t) left-bound positive))
      (F.absolute-from-source-contractible r (suc N) (advance r q) t
        (late-stage-zero (shift-index r (suc N)) (shift-index r (advance r q))
          (shift-index r t) right-bound))

  page-zero-bounds : (r N q t : ℕ)
    → q ≤ 3 + (r + t) → 4 + t ≤ N → N ≤ r + q
    → isContr (Page.Layer r N q t .fst)
  page-zero-bounds r N q t left-bound positive right-bound = page-zero-shifted r N q t
    (subst (q ≤_) (cong (3 +_) (sym (shift-index-sum r t))) left-bound)
    (subst (_≤ shift-index r N) (shift-index-constant 4 r t) (shift-index-order r positive))
    (subst (_≤ shift-index r (advance r q)) (shift-index-suc r (suc N))
      (shift-index-order r (suc-≤-suc (suc-≤-suc right-bound))))

  precision : ℕ → ℕ → ℕ → ℕ
  precision p b t = (3 + (t + p)) + b

  whitehead-index : ℕ → ℕ → ℕ
  whitehead-index p t = 3 + (t + p)

  Entry : ℕ → ℕ → ℕ → ℕ → AbGroup (ℓ-max ℓB ℓG)
  Entry r p b t = Page.Layer r (precision p b t) (whitehead-index p t) t

  entry-zero : (r p b t : ℕ) → p ≤ r → b ≤ r → 1 ≤ p + b
    → isContr (Entry r p b t .fst)
  entry-zero r p b t column-bound row-bound positive =
    page-zero-bounds r (precision p b t) (whitehead-index p t) t
      (subst (whitehead-index p t ≤_) (cong (3 +_) (+-comm t r))
        (≤-+ˡ {k = 3} (≤-+ˡ {k = t} column-bound)))
      (subst (4 + t ≤_) (+-assoc (3 + t) p b)
        (subst (_≤ (3 + t) + (p + b)) (+-suc (3 + t) 0 ∙ cong suc (+-zero (3 + t)))
          (≤-+ˡ {k = 3 + t} positive)))
      (subst (precision p b t ≤_) (+-comm (whitehead-index p t) r)
        (≤-+ˡ {k = whitehead-index p t} row-bound))

  positive-entry-finitely-zero : (p b t : ℕ) → 1 ≤ p + b
    → isContr (Entry (p + b) p b t .fst)
  positive-entry-finitely-zero p b t = entry-zero (p + b) p b t
    (b , +-comm b p) (p , refl)
