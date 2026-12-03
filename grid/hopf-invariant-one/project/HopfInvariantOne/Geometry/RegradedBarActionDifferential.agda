{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RegradedBarActionDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.ActualOperationFreeBar as B
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as P
import HopfInvariantOne.Geometry.NativeBarActionDifferential as Native
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as E
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G

private
  natural : (U V : ℕ → Type₀) (f : (i : ℕ) → U i → V i) {i j : ℕ} (p : i ≡ j) (x : U i) →
    f j (subst U p x) ≡ subst V p (f i x)
  natural U V f {i} p x = J (λ j q → f j (subst U q x) ≡ subst V q (f i x))
    (cong (f i) (substRefl {B = U} x) ∙ sym (substRefl {B = V} (f i x))) p

module Bar (range : G.Cutoffs) (s : ℕ) where
  module High = E.Bar range (suc s) using (Y; action)
  module Low = E.Bar range s using (Y; action)
  d : (t : ℕ) → AbGroupHom (High.Y t) (Low.Y t)
  d t = B.In.differential range t s
  cast : {g t : ℕ} (p : g ≡ t) (y : High.Y g .fst) →
    d t .fst (subst (λ r → High.Y r .fst) p y) ≡ subst (λ r → Low.Y r .fst) p (d g .fst y)
  cast {g} {t} p y = natural (λ i → High.Y i .fst) (λ i → Low.Y i .fst) (λ i → d i .fst) {i = g} {j = t} p y
  action : (g e : ℕ) (θ : A.BasisWord e) (y : High.Y g .fst) →
    d (g + e) .fst (High.action g e θ y) ≡ Low.action g e θ (d g .fst y)
  action g zero θ y = cast {g = g} {t = g + zero} (sym (+-zero g)) y
  action g (suc a) θ y = cast {g = suc a + g} {t = g + suc a} p (P.At.action range a θ g (suc s) .fst y)
    ∙ cong (subst (λ r → Low.Y r .fst) p) (Native.At.commutes range s a θ g y)
    where p = +-comm (suc a) g

