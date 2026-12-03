{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarGeometricFormPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom; GroupHom≡; makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Params
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Word
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FullStableFormAnnihilation as Kill
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module E = Ext.At range s k w ample X using (H; Values; module In)
  module From (values : E.Values) (r : ℕ) (bound : r ≤ w) where
    private
      N = suc (k + r)
      module P = Bar.In range r using (B; free-leading; positive-leading; unit-leading)
      module S = G.In.At range (suc s) r using (module P; lists; module Sum)
      module V = E.In values r bound using (extension; on-positive-word; on-unit; module Cell)
      module R = Full.Forms X N using (G)
      module B = Forms.At (P.B s) (P.B (suc s)) ℤ/2 using (Forms; form-equal; vanishes)
      module Functional (f : R.G .fst) where
        raw = compGroupHom V.extension (f .fst)
        positive = compGroupHom (P.positive-leading s) raw
        cell : (q : S.P.Profile) (v : Word.Labels (S.lists q)) → positive .fst (S.Sum.basis q .fst (Word.axis (S.lists q) v)) ≡ AbGroupStr.0g (ℤ/2 .snd)
        cell q (a , z) = cong (f .fst .fst) (V.on-positive-word q (a , z)) ∙ Z.vanishes tail-value
          where
          module C = Params.Cell s k w ample r bound q
          module T = G.In.At range s C.t using (lists; module Sum)
          profile = V.Cell.tail-profile q
          θ = Op.At.Sum.basis C.e a .fst true
          tail-value = values C.t C.fits .fst (T.Sum.basis profile .fst (Word.axis (T.lists profile) z))
          module Z = Kill.At.Operation X N f (k + C.t) (q .fst F.zero) C.stable θ (cong suc C.shifts)
        zero : positive ≡ trivGroupHom
        zero = Word.Total.Into.separates range (suc s) r ℤ/2 positive trivGroupHom cell
    pull : AbGroupHom R.G B.Forms
    pull .fst f .fst = Functional.raw f
    pull .fst f .snd = GroupHom≡ (funExt (λ z → cong (λ h → h .fst z) (Functional.zero f)))
    pull .snd = makeIsGroupHom λ _ _ → B.form-equal (GroupHom≡ refl)
    on-word : (f : R.G .fst) (z : P.free-leading s .fst) → pull .fst f .fst .fst z ≡ f .fst .fst (V.extension .fst z)
    on-word f z = refl
    on-unit : (f : R.G .fst) (z : P.B s .fst) → pull .fst f .fst .fst (P.unit-leading s .fst z) ≡ f .fst .fst (values r bound .fst z)
    on-unit f z = cong (f .fst .fst) (V.on-unit z)
