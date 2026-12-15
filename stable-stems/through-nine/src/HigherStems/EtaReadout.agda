{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EtaReadout where

-- Transfer a detected observation through an actual eta-cone square.
-- The connecting relation and its vanishing correction are geometric
-- inputs.  No assertion that a formal Steenrod cycle is realized is made.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; suc)
open import Cubical.Data.Nat.Properties using (+-suc; +-zero)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SuspendedSqWitness as Witness
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect

module At (k : ℕ) (f : S₊∙ (3 + k) →∙ S₊∙ (2 + k))
  {bound : 2 ≤ 2 + k}
  (witness : Witness.Witness (Cof.PointedArrow.Cofiber f) (2 + k) 2 bound)
  {A B : Pointed₀} (p : A →∙ B)
  (u : S₊∙ (2 + k) →∙ B) (v : S₊∙ (3 + k) →∙ A)
  (square : p ∘∙ v ≡ u ∘∙ f) where

  n = 2 + k
  module C = Cof.PointedArrow p
  module M = Cof.PointedArrow f
  module S = Square.At f p v u (λ x → cong (λ z → z .fst x) (sym square))
  module E = LES.Sequence p ℤ/2 (suc n)
  module E′ = LES.Sequence f ℤ/2 (suc n)
  private
    module D = Detect.At k n 2 (1 , refl) bound f
    module G = AbGroupStr (coHomRedGr (n + 2) ℤ/2 C.Cofiber .snd)
    module G′ = AbGroupStr (coHomRedGr (n + 2) ℤ/2 M.Cofiber .snd)

  -- The connecting map ends in suc (suc n); the positive square API
  -- uses n + 2. Keep this degree alignment in the naturality equation.
  output-path : suc (suc n) ≡ n + 2
  output-path = sym (+-suc n 1 ∙ cong suc (+-suc n 0 ∙ cong suc (+-zero n)))

  raise : {X : Pointed₀} → coHomRed (suc (suc n)) ℤ/2 X → coHomRed (n + 2) ℤ/2 X
  raise {X} = subst (λ d → coHomRed d ℤ/2 X) output-path

  raise-zero : {X : Pointed₀} → raise {X} (0ₕ∙ (suc (suc n))) ≡ 0ₕ∙ (n + 2)
  raise-zero = fromPathP (λ i → 0ₕ∙ (output-path i))

  connecting : coHomRed (suc n) ℤ/2 A → coHomRed (n + 2) ℤ/2 C.Cofiber
  connecting r = raise (E.connecting .fst r)

  connecting-square : (r : coHomRed (suc n) ℤ/2 A) →
    coHomFun∙ (n + 2) S.map (connecting r)
      ≡ raise (E′.connecting .fst (coHomFun∙ (suc n) v r))
  connecting-square r = sym (substCommSlice
      (λ d → coHomRed d ℤ/2 C.Cofiber) (λ d → coHomRed d ℤ/2 M.Cofiber)
      (λ d → coHomFun∙ d S.map) output-path (E.connecting .fst r))
    ∙ cong raise (S.In.connecting-square ℤ/2 (suc n) r)

  -- Pulling the cofiber class to the eta cone preserves its actual
  -- restriction to the bottom sphere, including the pointed square.
  bottom : (a : coHomRed n ℤ/2 C.Cofiber) →
    coHomFun∙ n M.quotient (coHomFun∙ n S.map a)
      ≡ coHomFun∙ n u (coHomFun∙ n C.quotient a)
  bottom a = Exact.Functor.compose ℤ/2 n M.quotient S.map a
    ∙ Exact.Functor.homotopy ℤ/2 n (S.map ∘∙ M.quotient)
      (C.quotient ∘∙ u) (λ _ → refl) a
    ∙ sym (Exact.Functor.compose ℤ/2 n u C.quotient a)

  -- The relation may already have been reduced by cohomological support
  -- on the two-cell eta cone. This is the form used by Steenrod columns.
  detects-pulled : (a : coHomRed n ℤ/2 C.Cofiber) (r : coHomRed (suc n) ℤ/2 A) →
    coHomFun∙ (n + 2) S.map (connecting r)
      ≡ Sq.SqRed⁺ n 2 (coHomFun∙ n S.map a) →
    ¬ (coHomFun∙ n u (coHomFun∙ n C.quotient a) ≡ 0ₕ∙ n) →
    ¬ (coHomFun∙ (suc n) v r ≡ 0ₕ∙ (suc n))
  detects-pulled a r relation nz null =
    D.detects witness (coHomFun∙ n S.map a)
      (λ e → nz (sym (bottom a) ∙ e))
      (sym relation ∙ connecting-square r
        ∙ cong (λ x → raise (E′.connecting .fst x)) null
        ∙ cong raise (IsGroupHom.pres1 (E′.connecting .snd)) ∙ raise-zero)

  pull-relation : (a : coHomRed n ℤ/2 C.Cofiber) (r : coHomRed (suc n) ℤ/2 A)
    (extra : coHomRed (n + 2) ℤ/2 C.Cofiber) →
    connecting r ≡ G._+_ (Sq.SqRed⁺ n 2 a) extra →
    coHomFun∙ (n + 2) S.map extra ≡ 0ₕ∙ (n + 2) →
    coHomFun∙ (n + 2) S.map (connecting r)
      ≡ Sq.SqRed⁺ n 2 (coHomFun∙ n S.map a)
  pull-relation a r extra relation extra-zero =
    cong (coHomFun∙ (n + 2) S.map) relation
      ∙ IsGroupHom.pres· (coHomHom∙ {G = ℤ/2} (n + 2) S.map .snd)
        (Sq.SqRed⁺ n 2 a) extra
      ∙ cong₂ G′._+_ (Sq.SqRed⁺-natural n 2 S.map a) extra-zero
      ∙ G′.+IdR _

  -- A realized connecting relation with an extra term is sufficient when
  -- that term vanishes after pullback. It need not vanish on the tower.
  detects : (a : coHomRed n ℤ/2 C.Cofiber) (r : coHomRed (suc n) ℤ/2 A)
    (extra : coHomRed (n + 2) ℤ/2 C.Cofiber) →
    connecting r ≡ G._+_ (Sq.SqRed⁺ n 2 a) extra →
    coHomFun∙ (n + 2) S.map extra ≡ 0ₕ∙ (n + 2) →
    ¬ (coHomFun∙ n u (coHomFun∙ n C.quotient a) ≡ 0ₕ∙ n) →
    ¬ (coHomFun∙ (suc n) v r ≡ 0ₕ∙ (suc n))
  detects a r extra relation extra-zero =
    detects-pulled a r (pull-relation a r extra relation extra-zero)

  -- A tower often names the previous observation b separately from a.
  -- Its proved restriction equation transfers the previously known readout.
  detects-restriction : (a : coHomRed n ℤ/2 C.Cofiber) (b : coHomRed n ℤ/2 B)
    (r : coHomRed (suc n) ℤ/2 A) → coHomFun∙ n C.quotient a ≡ b →
    coHomFun∙ (n + 2) S.map (connecting r)
      ≡ Sq.SqRed⁺ n 2 (coHomFun∙ n S.map a) →
    ¬ (coHomFun∙ n u b ≡ 0ₕ∙ n) →
    ¬ (coHomFun∙ (suc n) v r ≡ 0ₕ∙ (suc n))
  detects-restriction a b r restriction relation nz =
    detects-pulled a r relation (λ e → nz (sym (cong (coHomFun∙ n u) restriction) ∙ e))
