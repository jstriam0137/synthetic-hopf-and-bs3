{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualBinaryCoordinates where

-- The binary-octahedral coordinate is constructed from the two actual
-- marking circles and the actual local spin kernel.  Its comparison is
-- the original literal torsor projection on fundamental groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Data.Int using (pos)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (module Reader)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (isSetFin)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as Oriented
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as Triangle
import SyntheticGeometry.BS3.Octahedral.PoleRotationOrder as PoleOrder
import SyntheticGeometry.BS3.Octahedral.MarkedBinaryRecognition as Binary
import SyntheticGeometry.BS3.LowerGeometry.CoverStabilizer as Cover
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as Subgroups
import SyntheticGeometry.BS3.LowerGeometry.ActualRotationKernel as Kernel
import SyntheticGeometry.BS3.LowerGeometry.CyclicMarkedFrames as Cyclic
import SyntheticGeometry.BS3.LowerGeometry.MarkedSpinFrames as Spin
import SyntheticGeometry.BS3.CyclicSmallOrders as Small

private
  vertices-set : (U : C.Base) → isSet (C.Vertices U)
  vertices-set U = PT.rec isPropIsSet
    (λ p → subst (λ U → isSet (C.Vertices U)) p
      (isOfHLevelRespectEquiv 2 (invEquiv C.vertices-at-origin)
        (isSet× isSetFin isSetBool))) (C.T.path-from-origin U)

module Based (t : F.FramesAt C.origin) where
  private
    w : F.Frames
    w = C.origin , t
    G : Group (ℓ-suc ℓ-zero)
    G = πGr 0 (F.Frames , w)
    module GG = GroupStr (G .snd)
    module K = Kernel.Based t using (q; onto; only; exponent)
    module Q = IsGroupHom (K.q .snd)
    module S = Subgroups.Family F.FramesAt t using
      (flag; axis; diagonal; axis-monodromy; diagonal-monodromy; pair-monodromy; module Ax; module Di; module Fl)
    module P = Cover.Cover (λ (w : F.Frames) → C.Vertices (w .fst))
      (λ w → vertices-set (w .fst)) w Oriented.chosen
      using (L; monodromy; inclusion; inclusion-injective; inclusion-fixes)
    module PH = IsGroupHom (P.inclusion .snd)
    module FH = IsGroupHom (S.Fl.inclusion .snd)
    module PG = GroupStr (P.L .snd)
    module FG = GroupStr (S.Fl.L .snd)
    module Read = Reader R.rotation-group using (loop-coordinate)
    infixl 7 _*_
    _*_ = GG._·_
    unit = GG.1g

    pole-monodromy : (p : G .fst)
      → C.vertices-at-origin .fst (P.monodromy p)
        ≡ R.act (R.inverse (K.q .fst p)) Triangle.pole
    pole-monodromy = ST.elim
      (λ _ → isProp→isSet (isSet× isSetFin isSetBool _ _))
      (λ p → Read.loop-coordinate R.act Oriented.chosen (cong fst p)
        ∙ cong (R.act (R.inverse (K.q .fst ST.∣ p ∣₂)))
          (secEq C.vertices-at-origin Triangle.pole))

  module FromGenerators
    (pole : Σ[ h ∈ GroupHom ℤGroup P.L ] ((g : P.L .fst) → PT.∥ fiber (h .fst) g ∥₁))
    (flag : Σ[ h ∈ GroupHom ℤGroup S.Fl.L ] ((g : S.Fl.L .fst) → PT.∥ fiber (h .fst) g ∥₁)) where
    private
      r₀ = pole .fst .fst (pos 1)
      b₀ = flag .fst .fst (pos 1)
      r = P.inclusion .fst r₀
      b = S.Fl.inclusion .fst b₀
      r₀² = PG._·_ r₀ r₀
      r₀⁴ = PG._·_ r₀² r₀²
      b₀² = FG._·_ b₀ b₀
      z = (r * r) * (r * r)

      fourth-nontrivial : z ≡ unit → Empty.⊥
      fourth-nontrivial same = Small.Eight.fourth-nontrivial P.L
        (pole .fst) (pole .snd) (Spin.pole-order (w , Oriented.chosen))
        (P.inclusion-injective r₀⁴ PG.1g
          (PH.pres· r₀² r₀² ∙ cong₂ _*_ (PH.pres· r₀ r₀) (PH.pres· r₀ r₀)
            ∙ same ∙ sym PH.pres1))

      square-nontrivial : b * b ≡ unit → Empty.⊥
      square-nontrivial same = Small.Four.square-nontrivial S.Fl.L
        (flag .fst) (flag .snd) (Spin.flag-order S.flag)
        (S.Fl.inclusion-injective b₀² FG.1g (FH.pres· b₀ b₀ ∙ same ∙ sym FH.pres1))

      r-fixes : R.act (R.inverse (K.q .fst r)) Triangle.pole ≡ Triangle.pole
      r-fixes = sym (pole-monodromy r)
        ∙ cong (C.vertices-at-origin .fst) (P.inclusion-fixes r₀)
        ∙ secEq C.vertices-at-origin Triangle.pole

      flag-fixes : Path (C.Axes C.origin × O.Diagonals C.origin)
        (S.Ax.monodromy b , S.Di.monodromy b) (S.axis , S.diagonal)
      flag-fixes = sym (S.pair-monodromy b) ∙ S.Fl.inclusion-fixes b₀

      b-fixes-axis : R.act-axis (R.inverse (K.q .fst b)) A.z-axis ≡ A.z-axis
      b-fixes-axis = sym (S.axis-monodromy b)
        ∙ cong (C.axes-at-origin .fst)
          (cong {A = C.Axes C.origin × O.Diagonals C.origin} {B = λ _ → C.Axes C.origin} fst flag-fixes)
        ∙ secEq C.axes-at-origin A.z-axis

      z-in-kernel : K.q .fst z ≡ R.identity
      z-in-kernel = Q.pres· (r * r) (r * r)
        ∙ cong₂ R.compose (Q.pres· r r) (Q.pres· r r)
        ∙ PoleOrder.pole-fourth (K.q .fst r) r-fixes

      b-edge : K.q .fst b ≡ Triangle.edge
      b-edge = choose (Triangle.flag-options (K.q .fst b) b-fixes-axis
        (sym (S.diagonal-monodromy b)
          ∙ cong (O.diagonals-at-origin .fst)
            (cong {A = C.Axes C.origin × O.Diagonals C.origin} {B = λ _ → O.Diagonals C.origin} snd flag-fixes)
          ∙ secEq O.diagonals-at-origin O.main-diagonal))
        where
        choose : (K.q .fst b ≡ R.identity) ⊎ (K.q .fst b ≡ Triangle.edge)
          → K.q .fst b ≡ Triangle.edge
        choose (inl p) = Empty.rec (square-nontrivial (K.exponent b p))
        choose (inr p) = p

      module Recognition = Binary.Recognition K.q K.onto K.exponent K.only r b
        r-fixes b-edge square-nontrivial using (module Kernel)

    coordinate : PT.∥ Σ[ e ∈ GroupIso B.binary-octahedral-group G ]
      ((g : B.Form) → K.q .fst (Iso.fun (e .fst) g) ≡ R.quotient g) ∥₁
    coordinate = Recognition.Kernel.from-marked-lifts z-in-kernel fourth-nontrivial

  abstract
    frame-coordinate : PT.∥ Σ[ e ∈ GroupIso B.binary-octahedral-group G ]
      ((g : B.Form) → K.q .fst (Iso.fun (e .fst) g) ≡ R.quotient g) ∥₁
    frame-coordinate = PT.rec PT.squash₁
      (λ p → PT.rec PT.squash₁ (FromGenerators.coordinate p) (Cyclic.flag-cyclic S.flag))
      (Cyclic.pole-cyclic (w , Oriented.chosen))
