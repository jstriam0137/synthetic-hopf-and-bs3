{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleProjectiveBase where

-- The preceding-space hypothesis for the first join is unconditional:
-- every mask of weight t evaluates to the t-th projective power.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; <-weaken)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Algebra.AdmissibleRPMonomials as RP
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Serre.BorelRPPowerDetection as Detect
import HopfInvariantOne.Serre.AdmissibleFiberMaskWindow as Window
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Geometry.EMAdmissibleCobarWeights as Coeff
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Gen
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan

module At (D : ℕ) where
  module P = Chart.At 0 D
  module H = Coeff.At 0 D
  module A = Mon.At P.B.X
  module S = H.C.S
  module W = Window.At 0 D
  private
    pow : ∀ r x → Detect.Good x → Detect.Good (A.power r x)
    pow zero x hx = refl
    pow (suc r) x hx = subst Detect.Good (sym (A.convert x (A.power r x))) (Detect.multiply x (A.power r x) hx (pow r x hx))
    all : ∀ {l} (ls : V.Vec H.C.Letter l) (m : Mask l) → Detect.Good (weight (H.C.degrees ls) m , S.product (H.C.degrees ls) (H.C.classes ls) m)
    all V.[] tt = refl
    all (j V.∷ ls) (false , m) = all ls m
    all (((w , adm , bound) , r) V.∷ ls) (true , m) = subst Detect.Good (cong (A.tag _) (sym (Cartan.Construction.cupH⁺-source P.B.X p q x y)))
      (Detect.multiply (p , x) (q , y) (pow (twoPower r) (H.W.U.generator w) (Detect.letter (w , adm , <-weaken bound))) (all ls m))
      where
      p = H.C.value ((w , adm , bound) , r) .fst
      q = weight (H.C.degrees ls) m
      x = H.C.value ((w , adm , bound) , r) .snd
      y = S.product (H.C.degrees ls) (H.C.classes ls) m
    Data : V.Vec ℕ H.Fd.count → Type₀
    Data ks = Σ (S.family ks) (H.M.M.primitive-family ks)
    mask-value : (m : Mask H.Fd.count) → Detect.Good (P.wt m , S.product H.H.weights H.classes m)
    mask-value m = transport (λ i → Detect.Good (weight (H.weights i) m , S.product (H.weights i)
      (subst-filler Data H.weights (H.C.classes H.letters , H.C.primitives H.letters) i .fst) m)) (all H.letters m)
  module In (t : ℕ) (le : t ≤ D) where
    unique : isContr (P.C.Slice t)
    unique = isOfHLevelRespectEquiv 0 (invEquiv (W.In.monomials t le)) (RP.monomial t)
    scalar : AbGroupEquiv Scalars (P.V t)
    scalar .fst = isoToEquiv (iso (λ x _ → x) (λ f → f (unique .fst)) (λ f → funExt λ u → cong f (unique .snd u)) (λ _ → refl))
    scalar .snd = makeIsGroupHom λ _ _ → refl
    projective : (i : P.C.Slice t) → P.value t i ≡ Ring.eRP∞^ t
    projective (m , e) = cong (subst (λ j → coHom j ℤ/2 P.B.X) e) (mask-value m) ∙ fromPathP (cong Ring.eRP∞^ e)
    chart = compGroupEquiv (compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 t)) Bits.binary) scalar
  previous : P.Previous
  P.Previous.chart previous = In.chart
  P.Previous.selected previous t le i = cong (Gen.coordinate t .fst) (In.projective t le i) ∙ Gen.reads t true
  P.Previous.missing previous t le i j ne = Empty.rec (ne (cong fst (sym (In.unique t le .snd i) ∙ In.unique t le .snd j)))
