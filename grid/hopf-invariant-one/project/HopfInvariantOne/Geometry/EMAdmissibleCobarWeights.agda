{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleCobarWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (zero-<suc)
open import Cubical.Data.Bool using (_and_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as Vec
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients using (equal; partition)
import HopfInvariantOne.Geometry.EMAdmissibleCoproductMatrix as Matrix
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors
import HopfInvariantOne.Serre.AdmissibleCobarHilbert as Hilbert

private
  tab-map : {A B : Type₀} {l : ℕ} (f : A → B) (v : F.Fin l → A) → V.map f (Vec.FinVec→Vec v) ≡ Vec.FinVec→Vec (λ i → f (v i))
  tab-map {l = zero} f v = refl
  tab-map {l = suc l} f v = cong (f (v F.zero) V.∷_) (tab-map f (λ j → v (F.suc j)))

module At (k D : ℕ) where
  module Fd = Factors.At k D using (n; count; index; label; module B)
  module H = Hilbert.At k D using (weights; internal)
  module C = Matrix.At Fd.n
  module W = C.W
  module M = C.M
  letter : F.Fin Fd.count → C.Letter
  letter i = Fd.B.C.label (invEq Fd.index i .fst) , F.toℕ (invEq Fd.index i .snd)
  private
    square-iterates : (r : ℕ) (v : W.U.C.Class) → W.U.C.iterated-cup-square r v ≡ W.M.iterated-square r v
    square-iterates zero v = refl
    square-iterates (suc r) v = cong W.U.C.cup-square (square-iterates r v)
  labeled : (i : F.Fin Fd.count) → W.U.generator (Fd.label i .fst) ≡ C.value (letter i)
  labeled i = W.U.C.indexed-powers Fd.n zero-<suc (letter i .fst) (letter i .snd) W.U.fundamental
    ∙ square-iterates (letter i .snd) (W.U.generator (letter i .fst .fst))
    ∙ W.M.binary (letter i .snd) (W.U.generator (letter i .fst .fst))
  degree : (i : F.Fin Fd.count) → C.value (letter i) .fst ≡ H.internal i
  degree i = cong fst (sym (labeled i)) ∙ W.U.C.word-degree (Fd.label i .fst) (Fd.n , W.U.fundamental)
  letters = Vec.FinVec→Vec letter
  weights : C.degrees letters ≡ H.weights
  weights = tab-map (λ z → C.value z .fst) letter ∙ cong Vec.FinVec→Vec (funExt degree)
  private
    Data : V.Vec ℕ Fd.count → Type₀
    Data ks = Σ (C.S.family ks) (M.M.primitive-family ks)
  data-at-weights : Data H.weights
  data-at-weights = subst Data weights (C.classes letters , C.primitives letters)
  classes = data-at-weights .fst
  matrix : (a b : Mask Fd.count) (ρ : (d : ℕ) → AbGroupHom (C.T.Gr d) Scalars)
    (reads : (x y : Mask Fd.count) → let z = M.Eᵢ.tensor H.weights classes x y in
      ρ (z .fst) .fst (z .snd) ≡ equal Fd.count a x and equal Fd.count b y) (m : Mask Fd.count) →
    ρ (weight H.weights m) .fst (coHomFun (weight H.weights m) W.add (C.S.product H.weights classes m))
      ≡ partition Fd.count a b m
  matrix = M.matrix H.weights classes (data-at-weights .snd)
