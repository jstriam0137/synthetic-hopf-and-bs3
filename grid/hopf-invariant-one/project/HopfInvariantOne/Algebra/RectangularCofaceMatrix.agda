{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularCofaceMatrix where

-- Coefficients of the genuine assembled primitive coface polynomial.
-- Unit insertions test a zero output slot. An internal split tests the
-- literal exterior product coefficient in the adjacent output slots;
-- a retained slot tests equality and recurses. All variables are the
-- previously constructed actual bounded Milnor monomials.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as BitsSum
import HopfInvariantOne.Algebra.RectangularPartitionSums as RowsSum
import HopfInvariantOne.Algebra.RectangularPartitionCoefficients as Coefficients
import HopfInvariantOne.Algebra.RectangularCofaceLayouts as Layouts
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as All
import HopfInvariantOne.Algebra.PolynomialCoefficients as Poly
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as Exterior
open Layouts using (Layout; insert; split; retain)

module Morphism {ℓ ℓ′ : Level} (R : CommRing ℓ) (S : CommRing ℓ′)
  (f : AbGroupHom (CommRing→AbGroup R) (CommRing→AbGroup S)) where
  private
    module ER = BitsSum.Construction R
    module ES = BitsSum.Construction S
    module RR = RowsSum.Construction R
    module RS = RowsSum.Construction S
    module T = CommRingStr (S .snd)

  bit-natural : (b : ℕ) (c : Bits.Mask b) (term : Bits.Mask b → Bits.Mask b → R .fst)
    → f .fst (ER.partitionSum b c term) ≡ ES.partitionSum b c (λ a d → f .fst (term a d))
  bit-natural zero tt term = refl
  bit-natural (suc b) (false , c) term = bit-natural b c _
  bit-natural (suc b) (true , c) term = IsGroupHom.pres· (f .snd) _ _
    ∙ cong₂ T._+_ (bit-natural b c (λ a d → term (true , a) (false , d)))
      (bit-natural b c (λ a d → term (false , a) (true , d)))

  row-natural : (g b : ℕ) (row : Fin.Fin g → Bits.Mask b)
    (term : (Fin.Fin g → Bits.Mask b) → (Fin.Fin g → Bits.Mask b) → R .fst)
    → f .fst (RR.partition g b row term) ≡ RS.partition g b row (λ a d → f .fst (term a d))
  row-natural zero b row term = refl
  row-natural (suc g) b row term = bit-natural b (row Fin.zero) _
    ∙ ES.sum-cong b (row Fin.zero) _ _ (λ a d → row-natural g b (λ i → row (Fin.suc i))
      (λ as ds → term (RowsSum.consRow a as) (RowsSum.consRow d ds)))

  layout-natural : (g b : ℕ) {q : ℕ} (l : Layout q) (rows : Layouts.Construction.Rows R g b q)
    (term : Layouts.Construction.Rows R g b (suc q) → R .fst)
    → f .fst (Layouts.Construction.terms R g b l rows term)
      ≡ Layouts.Construction.terms S g b l rows (λ out → f .fst (term out))
  layout-natural g b insert rows term = refl
  layout-natural g b split rows term = row-natural g b (rows Fin.zero) _
  layout-natural g b (retain l) rows term = layout-natural g b l (λ i → rows (Fin.suc i)) _

module Matrix (g b : ℕ) where
  module L = Layouts.Construction BoolCR g b
  module C = Coefficients.Construction g b

  equal : (n : ℕ) → L.Rows n → L.Rows n → Bool
  equal n target out = All.allFin n (λ i → C.equalRows (target i) (out i))

  equal-self : (n : ℕ) (r : L.Rows n) → equal n r r ≡ true
  equal-self n r = All.all-complete n _ (λ i → C.equalRows-self (r i))

  equal-sound : (n : ℕ) (a d : L.Rows n) → equal n a d ≡ true → a ≡ d
  equal-sound n a d p = funExt λ i → C.equalRows-sound (a i) (d i) (All.all-sound n _ p i)

  value : {n : ℕ} → Layout n → L.Rows n → L.Rows (suc n) → Bool
  value {n} insert rows target = C.equalRows (target Fin.zero) L.emptyRow
    and equal n (λ i → target (Fin.suc i)) rows
  value {suc n} split rows target =
    Exterior.partition (g · b) (C.Pack.pack (target Fin.zero)) (C.Pack.pack (target Fin.one)) (C.Pack.pack (rows Fin.zero))
      and equal n (λ i → target (Fin.suc (Fin.suc i))) (λ i → rows (Fin.suc i))
  value (retain l) rows target = C.equalRows (target Fin.zero) (rows Fin.zero)
    and value l (λ i → rows (Fin.suc i)) (λ i → target (Fin.suc i))

  private
    commute : (x y z : Bool) → x and (y and z) ≡ z and (x and y)
    commute false y false = refl
    commute false y true = refl
    commute true false false = refl
    commute true false true = refl
    commute true true false = refl
    commute true true true = refl

  coefficient : {n : ℕ} (l : Layout n) (rows : L.Rows n) (target : L.Rows (suc n))
    → L.terms l rows (equal (suc n) target) ≡ value l rows target
  coefficient insert rows target = refl
  coefficient {suc n} split rows target = L.E.congruence g b (rows Fin.zero) _ _
    (λ a d → commute (C.equalRows (target Fin.zero) a) (C.equalRows (target Fin.one) d) rest)
    ∙ sym (L.E.scale g b (rows Fin.zero) rest (λ a d → C.equalRows (target Fin.zero) a and C.equalRows (target Fin.one) d))
    ∙ cong (rest and_) (C.coefficient (target Fin.zero) (target Fin.one) (rows Fin.zero))
    ∙ CommRingStr.·Comm (BoolCR .snd) rest _
    where rest = equal n (λ i → target (Fin.suc (Fin.suc i))) (λ i → rows (Fin.suc i))
  coefficient {suc n} (retain l) rows target =
    sym (L.terms-scale l (λ i → rows (Fin.suc i)) (C.equalRows (target Fin.zero) (rows Fin.zero))
      (equal (suc n) (λ i → target (Fin.suc i))))
    ∙ cong (C.equalRows (target Fin.zero) (rows Fin.zero) and_)
      (coefficient l (λ i → rows (Fin.suc i)) (λ i → target (Fin.suc i)))

module Actual (q g b : ℕ) (position : Fin.Fin (suc (suc q))) where
  module A = Layouts.Actual q g b position
  module M = Matrix g b
  private module Co = Poly.Construction A.P.T.W.Variable A.P.T.W.variable-discrete

  monomial-coefficient : (target out : M.L.Rows (suc q))
    → Co.coefficient (A.P.Target.encode target) (A.P.T.P.monomial-value (A.P.Target.encode out))
      ≡ M.equal (suc q) target out
  monomial-coefficient target out = cases (M.equal (suc q) target out) refl
    where
    cases : (v : Bool) → M.equal (suc q) target out ≡ v
      → Co.coefficient (A.P.Target.encode target) (A.P.T.P.monomial-value (A.P.Target.encode out)) ≡ v
    cases true p = cong (λ r → Co.coefficient (A.P.Target.encode target) (A.P.T.P.monomial-value (A.P.Target.encode r)))
      (sym (M.equal-sound (suc q) target out p)) ∙ Co.coefficient-self (A.P.Target.encode target)
    cases false p = Co.coefficient-other (A.P.Target.encode target) (A.P.Target.encode out)
      (λ same → false≢true (sym p ∙ cong (M.equal (suc q) target) (sym (A.P.Target.encode-injective target out same))
          ∙ M.equal-self (suc q) target))

  polynomial-coefficient : (rows : M.L.Rows q) (target : M.L.Rows (suc q))
    → Co.coefficient (A.P.Target.encode target) (A.P.polynomial rows)
      ≡ M.value (Layouts.layout q position) rows target
  polynomial-coefficient rows target = cong (Co.coefficient (A.P.Target.encode target)) (A.polynomial-terms rows)
    ∙ Morphism.layout-natural A.P.T.Ring BoolCR (Co.coefficient-hom (A.P.Target.encode target))
        g b (Layouts.layout q position) rows (λ out → A.P.T.P.monomial-value (A.P.Target.encode out))
    ∙ M.L.terms-cong (Layouts.layout q position) rows _ _ (monomial-coefficient target)
    ∙ M.coefficient (Layouts.layout q position) rows target
