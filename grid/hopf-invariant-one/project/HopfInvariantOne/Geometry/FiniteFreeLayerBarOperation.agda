{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteFreeLayerBarOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteFreeLayerBarCoefficient as Coeff
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableOperationWordAction as Act
import HopfInvariantOne.Geometry.ShiftedFreeLayerWordAction as Word

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : G.Cutoffs) (s : ℕ) where
    private
      module L = T.Layer layer using (L; a; k; degree; offset; obs; weak; minimum; simple)
      module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module G)
      module E = Ext.Window.Row base w room layer range s using (Values; module By; module Y)
    open EMCoordinates L.L using (count; degree)
    module At (j : Fin count) (e : ℕ) (b : L.offset j + e ≤ w) (values : E.Values) where
      private
        g = L.offset j
        t = g + e
        k = suc (L.k + g)
        n = suc k
        small : e < n
        small = suc-≤-suc (≤-trans (≤SumRight {n = e} {k = g}) (≤-trans b (≤-trans room
          (≤-trans (≤SumRight {n = base} {k = h}) (≤-trans (≤SumLeft {n = L.k} {k = g}) ≤-sucℕ)))))
        H : ℕ → AbGroup ℓ-zero
        H d = coHomRedGr d ℤ/2 R.layer
        projection = R.G.P.projection j
        coordinate : H n .fst
        coordinate = subst (λ d → H d .fst) (sym (L.degree j)) ST.∣ projection ∣₂
        p : n + e ≡ L.a + t
        p = sym (+-assoc L.a g e)
        module S = Op.At.Sum e using (basis; hom-agreement)
        module V = Act.At.On k e small R.layer coordinate using (evaluation)
        module C = Coeff.Window.Row.At base w room layer range s j e b values using (inclusion; on-axis; module Into)
        module F = E.By values t b using (extend)
      -- The geometric action here is the represented operation evaluated on
      -- the actual pointed EM coordinate, transported to its internal offset.
      geometric : AbGroupHom (Op.At.Free e) (H (L.a + t))
      geometric = compGroupHom V.evaluation (Grade.At.hom H p)
      private
        axis : (θ : A.BasisWord e) (u : Scalars .fst) → C.inclusion .fst (S.basis θ .fst u) ≡ geometric .fst (S.basis θ .fst u)
        axis θ false = IsGroupHom.pres1 (compGroupHom (S.basis θ) C.inclusion .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.basis θ) geometric .snd))
        axis θ true = C.on-axis θ ∙ sym (Word.At.evaluate R.layer k e small (L.a + t) p θ
          (degree j) (L.degree j) projection (cong (degree j +_) (θ .snd .snd) ∙ (cong (_+ e) (sym (L.degree j)) ∙ p)))
      abstract
        represents : (a : Op.At.Free e .fst) → C.inclusion .fst a ≡ geometric .fst a
        represents = S.hom-agreement (H (L.a + t)) C.inclusion geometric axis
      module Into (coefficient : AbGroupHom (Op.At.Free e) (E.Y.Y t))
        (basis : (θ : A.BasisWord e) → coefficient .fst (S.basis θ .fst true) ≡ E.Y.action g e θ (values j)) where
        evaluates : (a : Op.At.Free e .fst) → F.extend .fst (geometric .fst a) ≡ coefficient .fst a
        evaluates a = cong (F.extend .fst) (sym (represents a)) ∙ C.Into.all-operations coefficient basis a
