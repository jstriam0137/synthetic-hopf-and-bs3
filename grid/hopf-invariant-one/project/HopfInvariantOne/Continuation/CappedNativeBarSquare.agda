{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarSquare where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.CappedNativeBarRow as Row
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.RightCapReindex as Weight

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst)
  (closed : N.d j 1 .fst β ≡ AbGroupStr.0g (N.N j 2 .snd)) (p k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K)
  (small′ : w ≤ suc k) (large′ : w ≤ suc K)
  {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) where
  private
    U = PointedArrow.Cofiber f
    L = PointedArrow.Cofiber g
    ar = p + 1
    module B = Bar.In range using (free-leading; differential)
    module V = Word.At range (suc p) K w large U
    module T = Word.At range p (suc K) w large′ L
    module High = Row.At range j β (suc p) k K w split small large U
    module Low = Row.At range j β p (suc k) (suc K) w (cong suc split) small′ large′ L
    module D (t : ℕ) = Geo.Differential f g ℤ/2 (suc t) using (differential)
    module C (i : ℕ) = Cap.At range i j β using (full; module Cycle)
    A B′ : ℕ → Type₀
    A t = coHomRed (suc t) ℤ/2 U
    B′ t = coHomRed (suc t) ℤ/2 L
  module From (u : V.Values) (v : T.Values) where
    private
      module H = High.From u
      module R = Low.From v
      up = V.In.extension u
      down = T.In.extension v
    Law = (i : ℕ) (b : i ≤ w) (z : B.free-leading i (suc p) .fst) →
      D.differential (K + i) .fst (up i b .fst z) ≡ down i b .fst (B.differential i p .fst z)
    Square : ℕ → Type₀
    Square d = (b : d ≤ w) (z : B.free-leading d (suc ar) .fst) →
      D.differential (k + d) .fst (H.map d b .fst z) ≡ R.map d b .fst (B.differential d ar .fst z)
    private
      low : (d : ℕ) → ¬ j ≤ d → Square d
      low d small-d b z = cong (D.differential (k + d) .fst)
        (cong (λ m → m b .fst z) (H.map-below d small-d))
        ∙ IsGroupHom.pres1 (D.differential (k + d) .snd)
        ∙ sym (cong (λ m → m b .fst (B.differential d ar .fst z)) (R.map-below d small-d))
      high : Law → (i : ℕ) → Square (i + j)
      high law i b z = cong (D.differential (k + d) .fst) (cong (λ m → m b .fst z) (H.map-above i))
        ∙ sym (substCommSlice A (λ t → B′ (suc t)) (λ t → D.differential t .fst) eq x)
        ∙ cong (subst (λ t → B′ (suc t)) eq)
            (law i inside capped ∙ cong (down i inside .fst) (C.Cycle.full-chain i closed p z))
        ∙ cong (λ q → subst B′ q y) (isSetℕ _ _ (cong suc eq) (Low.shift i))
        ∙ sym (cong (λ m → m b .fst (B.differential d ar .fst z)) (R.map-above i))
        where
        d = i + j
        inside = High.fits i b
        eq = High.shift i
        capped = C.full i (suc p) .fst z
        x = up i inside .fst capped
        y = down i inside .fst (C.full i p .fst (B.differential d ar .fst z))
    abstract
      commutes : Law → (d : ℕ) → Square d
      commutes law = Weight.At.all j Square (high law) low
