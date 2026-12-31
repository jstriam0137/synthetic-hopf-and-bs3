{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSpectrumMarks where

-- The two marks in degree fourteen are already independent modulo
-- doubles, before any upper bound on the integral group is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import SpectrumCharts using (G; class; from-base; seventh; seventh-at-one)
open SpectrumCharts.Products using (image; zero-class)
open import SpectrumPairings using (module SigmaSquare; read-class)
open import StableStems.SeventhRange using (projection)
open import ThreeByThree using (Period)
open import EighthClassification using (Klein)
open import KappaConstruction using (Kappa)
open import KappaIndependence using (residues; inclusion; first; second)
open import KappaMark using (κ₂; detects)
import StableStems.TwoValues as V
import KappaIndependence as K
import MarkedSigmaSquare as M
import SectionMarkings
import BilinearCalculation
import StemDescent as D

module At (k : ℕ) where
  private module S = SectionMarkings.At 14 k

  σ² : fst (G 14 k)
  σ² = S.up M.value

  reduce : GroupHom (G 14 k) residues
  reduce = S.project K.projection

  Bracket : fst (G 14 k) → Type₀
  Bracket x = Kappa (S.down x)

  abstract
    twice : Period 2 (G 14 k) σ²
    twice = S.period {2} M.value M.twice-σ²

    nonzero : σ² ≡ zero-class 14 k → ⊥
    nonzero = S.nonzero {M.value} M.nonzero

    square : fst inclusion ((1 , tt) , (0 , tt)) ≡ fst reduce σ²
    square = first ∙ sym (S.evaluates K.projection M.value)

    bracket : (x : fst (G 14 k)) → Bracket x ≡ (fst reduce x ≡ κ₂)
    bracket x = detects (S.down x)

    kappa : (x : fst (G 14 k)) → Bracket x →
      fst inclusion ((0 , tt) , (1 , tt)) ≡ fst reduce x
    kappa x p = second ∙ sym (transport (bracket x) p)

  -- The only hypothesis in this chart is vanishing of the stable
  -- image from S⁵. In particular no representative of κ is chosen.
  module Complete (h : D.ZeroImage) where
    private module C = D.Complete h
    chart : GroupEquiv Klein (G 14 k)
    chart = compGroupEquiv C.chart (from-base 14 k)

    abstract
      at-square : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ σ²
      at-square = cong S.up C.square

      at-kappa : Bracket (fst (fst chart) ((0 , tt) , (1 , tt)))
      at-kappa = subst Kappa (sym (S.base (fst (fst C.chart) ((0 , tt) , (1 , tt))))) C.bracket

module Square = SigmaSquare
σ = class 7 7 (projection 0)
σ² = At.σ² 0
module Seven = V.Cyclic 238 (seventh 7) σ (seventh-at-one 7)
module Values = V.Pair (G 14 0) σ² (At.twice 0)
private module F = BilinearCalculation.For Square.by-right Square.by-left Square.agrees

abstract
  sigma-square : Square.product σ σ ≡ σ²
  sigma-square = Square.evaluate σ σ (projection 7) (projection 13)
    (read-class 7 7 7 (projection 0)) (read-class 7 7 13 (projection 0))
    ∙ cong (image 14 0) M.marked-product

  calculate : (x y : fst (G 7 7)) → Square.product x y ≡
    pos (Seven.coefficient x) ℤ[ G 14 0 ]· (pos (Seven.coefficient y) ℤ[ G 14 0 ]· σ²)
  calculate x y = F.expand {σ} {x} {σ} {y} (Seven.coefficient x) (Seven.coefficient y)
    (Seven.expand x) (Seven.expand y) sigma-square

  alternatives : (x y : fst (G 7 7)) → Values.Either (Square.product x y)
  alternatives x y = subst Values.Either (sym (calculate x y))
    (Values.scale (Seven.coefficient x) _ (Values.times (Seven.coefficient y)))
