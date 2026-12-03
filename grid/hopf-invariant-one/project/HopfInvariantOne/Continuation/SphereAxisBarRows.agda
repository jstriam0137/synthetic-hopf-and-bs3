{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereAxisBarRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-natural)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.GradedSphericalOperation as Span
import HopfInvariantOne.Continuation.SphericalLeftOperationCartan as Left
import HopfInvariantOne.Continuation.RegradedBarWordExtension as Shift
import HopfInvariantOne.Continuation.SphereAxisLayerCoefficient as Cup

module At (i : ℕ) (u : coHomRed (3 + i) ℤ/2 (S₊∙ (3 + i))) where
  private
    P = 3 + i
    S = S₊∙ P
    C = PointedArrow.Cofiber
    axis : {A B : Pointed₀} → (A →∙ B) → (S ⋀∙ A →∙ S ⋀∙ B)
    axis f = idfun∙ S ⋀→∙ f
  module Layer {A B : Pointed₀} (f : A →∙ B) where
    private
      X = C f
      Y = C (axis f)
      module D = Span.Tagged Y
      module E = Span.Tagged (S ⋀∙ X)
      chart = Smash.Right.forward S f
      pull : E.Total → D.Total
      pull (d , y) = d , coHomFun∙ d chart y
      module U (d : ℕ) = Cup.At.AtLayer S P u f d
      module M = Span.Across X Y (P +_) U.coefficient
      squares : M.Squares
      squares n d x = cong pull (Left.At.squares X (2 + i) u n d x)
        ∙ D.same-degree _ (SqRed⁺-natural (P + d) n chart _)
    module From = Shift.At.From X Y (P +_) U.coefficient squares

  module Pair {A B Z : Pointed₀} (f : A →∙ B) (g : B →∙ Z)
    (range : G.Cutoffs) (s j l w : ℕ) (a : w ≤ 2 + j) (b : w ≤ 3 + j) (aa : w ≤ l) (bb : w ≤ suc l)
    (grade : (t : ℕ) → P + suc ((2 + j) + t) ≡ suc (l + t))
    (high : Word.At.Values range (suc s) (2 + j) w a (C f))
    (low : Word.At.Values range s (3 + j) w b (C g)) where
    private
      k = 2 + j
      grade′ : (t : ℕ) → P + suc (suc k + t) ≡ suc (suc l + t)
      grade′ t = +-suc P (suc (k + t)) ∙ cong suc (grade t)
      module H = Word.At range (suc s) k w a (C f)
      module L = Word.At range s (suc k) w b (C g)
      module D (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r))
      module F (r : ℕ) = Geo.Differential (axis f) (axis g) ℤ/2 (suc (l + r))
      module W (r : ℕ) = Bar.In range r
    module Next = Layer.From f range (suc s) k l w a aa grade high
    module Prev = Layer.From g range s (suc k) (suc l) w b bb grade′ low
    module HH = Word.At range (suc s) l w aa (C (axis f))
    module LL = Word.At range s (suc l) w bb (C (axis g))
    Law = (r : ℕ) (ok : r ≤ w) (z : W.free-leading r (suc s) .fst) →
      D.differential r .fst (H.In.extension high r ok .fst z) ≡ L.In.extension low r ok .fst (W.differential r s .fst z)
    abstract
      law : Law → (r : ℕ) (ok : r ≤ w) (z : W.free-leading r (suc s) .fst) →
        F.differential r .fst (HH.In.extension Next.values r ok .fst z) ≡
        LL.In.extension Prev.values r ok .fst (W.differential r s .fst z)
      law h r ok z = cong (F.differential r .fst) (Next.In.commutes r ok z)
        ∙ Cup.Pair.With.in-degree S f g i (j + r) u (suc (l + r)) (grade r) (grade′ r) (H.In.extension high r ok .fst z)
        ∙ cong (Prev.coefficient r .fst) (h r ok z) ∙ sym (Prev.In.commutes r ok (W.differential r s .fst z))
